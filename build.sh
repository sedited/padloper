#!/usr/bin/env bash
set -euo pipefail
ASK= CMP=
case ${1:-} in --ask) ASK=1; shift ;; --compared) CMP=1; shift ;; esac
[ $# = 3 ] || { echo "usage: build.sh [--ask|--compared] COMPONENT SRC OUTDIR   (where padloper.json is; SRC: the source tree, \"\" for the usual one; --ask: build nothing, 0 if it is up to date; --compared: only worker_cmp, for the worker that is there)" >&2; exit 2; }
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
mapfile -t AT < <(python3 "$HERE/search/project.py" adapters settings)
[ ${#AT[@]} = 2 ] || exit 2
SRC=$2
source "${AT[1]}" # the project's: SRC, CXX, FLAGS and LIBS
C=$1 A=${AT[0]}
mkdir -p "$3"
OUT=$(cd "$3" && pwd)
[ -f "$A/$C/sources" ] || { echo "no adapter for $C" >&2; exit 2; }
sources() { # a line +NAME stands for the sources of another adapter
  while read -r F; do
    case $F in +*) sources "${F#+}" | sed "s|^@|@../${F#+}/|" ;; *) echo "$F" ;; esac
  done < "$A/$1/sources"
}
SHARED=("$HERE/worker"); [ ! -d "$A/common" ] || SHARED=("$A/common" "${SHARED[@]}")
GIVEN="$SRC ${FLAGS[*]} $(command -v "$CXX")"; FLAGS+=("${SHARED[@]/#/-I}")
USED=("$A/$C") && for N in $(sed -n 's/^+//p' "$A/$C/sources"); do USED+=("$A/$N"); done
path() { case $1 in @*) echo "$A/${1#@}" ;; %*) echo "$HERE/worker/${1#%}" ;; *) echo "$1" ;; esac; }
# What the last build read, as the compiler wrote it down: @ and the name for a file of the adapters, % for one of the worker, whose
# content counts; the path for any other, whose size and time count. A file of ours that has the name of one of these and was not read
# may now come before it.
key() {
  local -a OWN OTHER NAMES
  mapfile -t OWN < <(grep '^[@%]' "$1") && mapfile -t OTHER < <(grep -v '^[@%]' "$1")
  for F in "${OWN[@]}" "${OTHER[@]}"; do [ -f "$(path "$F")" ] || return 1; done
  mapfile -t NAMES < <(sed 's|.*/||; s|^[@%]||' "$1" | LC_ALL=C sort -u)
  { cat "${BASH_SOURCE[0]}" "${AT[1]}"; echo "$GIVEN"; for N in "${USED[@]}"; do cat "$N/sources"; done
    for F in "${OWN[@]}"; do echo "$F"; cat "$(path "$F")"; done
    for F in "${OTHER[@]}" "${LIBS[@]}"; do [ ! -f "$F" ] || stat -c '%n %s %Y' "$F"; done
    LC_ALL=C comm -12 <(printf '%s\n' "${NAMES[@]}") <(find "${USED[@]}" "${SHARED[@]}" -type f -printf '%f\n' | LC_ALL=C sort -u) | sed 's/^/both /'
  } | sha256sum | cut -d' ' -f1
}
if [ -x "$OUT/worker" ] && [ -f "$OUT/files" ] && [ "$(cat "$OUT/key" 2>/dev/null)" = "$(key "$OUT/files")" ]; then
  [ -n "$CMP" ] && ! cmp -s "$OUT/key" "$OUT/key_cmp" || exit 0
elif [ -n "$CMP" ]; then echo "$C: the worker in $OUT is not up to date" >&2; exit 1; fi
[ -z "$ASK" ] || exit 1
WRAP=(-Wl,--wrap=malloc,--wrap=free,--wrap=calloc,--wrap=realloc)
T=$(mktemp -d "$OUT/obj.XXXXXX")
trap 'rm -rf "$T"' EXIT
touch "$T/begun"
PIDS=() OBJ=() COV=() N=0
while read -r F; do
  case $F in =*) WRAP+=(-Wl,--wrap="${F#=}"); continue ;; esac
  X=() P=$SRC/$F
  case $F in @*) P=$A/$C/${F#@}; X=(-fno-access-control) ;; esac
  if [ -n "$CMP" ]; then "$CXX" "${FLAGS[@]}" -fsanitize-coverage=trace-pc-guard,pc-table,trace-cmp "${X[@]}" -c "$P" -o "$T/cmp$N.o" & PIDS+=($!); OBJ+=("$T/cmp$N.o") N=$((N + 1)); continue; fi
  "$CXX" "${FLAGS[@]}" "${X[@]}" -MMD -MF "$T/part$N.d" -c "$P" -o "$T/part$N.o" & PIDS+=($!)
  "$CXX" "${FLAGS[@]}" -fsanitize-coverage=trace-pc-guard,pc-table "${X[@]}" -MMD -MF "$T/cov$N.d" -c "$P" -o "$T/cov$N.o" & PIDS+=($!)
  OBJ+=("$T/part$N.o") COV+=("$T/cov$N.o") N=$((N + 1))
done < <(sources "$C")
if [ -n "$CMP" ]; then
  for P in "$A/$C/adapter.cpp" "$HERE/worker/cov.cpp"; do "$CXX" "${FLAGS[@]}" -DPADLOPER_COV -DPADLOPER_CMP -c "$P" -o "$T/$(basename "$P").o" & PIDS+=($!); done
  for P in "${PIDS[@]}"; do wait "$P"; done
  "$CXX" -no-pie "${WRAP[@]}" "${OBJ[@]}" "$T/adapter.cpp.o" "$T/cov.cpp.o" "${LIBS[@]}" -lm -o "$T/worker_cmp"
  mv "$T/worker_cmp" "$OUT/" && cp "$OUT/key" "$OUT/key_cmp"
  exit 0
fi
"$CXX" "${FLAGS[@]}" -MMD -MF "$T/adapter.d" -c "$A/$C/adapter.cpp" -o "$T/adapter.o" & PIDS+=($!)
"$CXX" "${FLAGS[@]}" -DPADLOPER_FULL -MMD -MF "$T/full.d" -c "$A/$C/adapter.cpp" -o "$T/full.o" & PIDS+=($!)
"$CXX" "${FLAGS[@]}" -MMD -MF "$T/nocov.d" -c "$HERE/worker/cov.cpp" -o "$T/nocov.o" & PIDS+=($!)
"$CXX" "${FLAGS[@]}" -DPADLOPER_COV -MMD -MF "$T/covered.d" -c "$HERE/worker/cov.cpp" -o "$T/cov.o" & PIDS+=($!)
for P in "${PIDS[@]}"; do wait "$P"; done
"$CXX" -no-pie "${WRAP[@]}" "${OBJ[@]}" "$T/adapter.o" "$T/nocov.o" "${LIBS[@]}" -lm -o "$T/worker"
"$CXX" -no-pie "${WRAP[@]}" "${OBJ[@]}" "$T/full.o" "$T/nocov.o" "${LIBS[@]}" -lm -o "$T/worker_full"
"$CXX" -no-pie "${WRAP[@]}" "${COV[@]}" "$T/adapter.o" "$T/cov.o" "${LIBS[@]}" -lm -o "$T/worker_cov"
"$T/worker" --schema > "$T/schema.json"
sources "$C" | grep '^=' | grep -v '^=_ZNSt' | tr -d '=' | LC_ALL=C sort > "$T/named" || true
nm --defined-only "$T/worker" | awk '$2 != "w" {print $3}' | LC_ALL=C sort | LC_ALL=C comm -23 "$T/named" - | while read -r S; do echo "$C: there is no function $S, its part stays empty" >&2; done
cat "$T"/*.d | sed 's/^[^:]*\.o://; s/\\$//' | tr -s ' ' '\n' | grep . | while read -r F; do F=$(realpath -s "$F"); case $F in "$A"/*) echo "@${F#"$A"/}" ;; "$HERE"/worker/*) echo "%${F#"$HERE"/worker/}" ;; *) echo "$F" ;; esac; done | LC_ALL=C sort -u > "$T/files"
mv "$T/files" "$OUT/files"
KEY=$(key "$OUT/files") || { echo "$C: the files it was built from could not be read again" >&2; exit 1; }
while read -r F; do F=$(path "$F"); if [ "$F" -nt "$T/begun" ]; then echo "$C: $F changed while it was built" >&2; KEY=changed; fi; done < "$OUT/files"
mv "$T/worker" "$T/worker_cov" "$T/worker_full" "$T/schema.json" "$OUT/"
echo "$KEY" > "$OUT/key"
