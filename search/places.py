from __future__ import annotations

import bisect
import collections
import functools
import json
import re
import subprocess
import sys
from pathlib import Path

from engine import CAUSE_COST

LEAST_LABEL_COST, SAMPLES_PER_CALL, LEAST_SAMPLE_DISTANCE = 1e7, 4000, 300_000
# a judgement: with 0.3 or 0.7 the same finds had 13 or 41 causes instead of 24, so counts compare searches and mean little alone
SAME_CAUSE_SHARE = 0.5
LEAST_PLACE_SHARE = 0.002
OWN_NAMESPACE = "padloper::"


@functools.cache
def names(exe):
    rows = [l.split() for l in subprocess.run(["nm", "-n", "--defined-only", exe], capture_output=True, text=True, check=True).stdout.splitlines()]
    rows = [(int(at, 16), name) for at, kind, name in rows if kind in "tTwWiuV"]
    plain = subprocess.run(["c++filt", "-p"], input="\n".join(n for _, n in rows), capture_output=True, text=True, check=True).stdout.splitlines()
    return [at for at, _ in rows], [n.split(" [clone")[0] for n in plain]


def wanted(target, position, cost):
    return [*position, max(LEAST_SAMPLE_DISTANCE, int(cost / SAMPLES_PER_CALL)), target]


def shares(found, exe):
    out = collections.Counter()
    at, name = names(exe)
    for place, n in found.items():
        out[name[bisect.bisect(at, int(place)) - 1] if place.isdigit() else place] += n
    own = {n: v for n, v in out.most_common() if not n.startswith(OWN_NAMESPACE)}
    return {n: round(v / sum(own.values()), 4) for n, v in own.items() if v >= LEAST_PLACE_SHARE * sum(own.values())}


def common(a, b):
    return sum(min(v, b.get(n, 0)) for n, v in a.items())


def causes(rows):
    out = []
    for claim, where, row in sorted(rows, key=lambda r: -r[0]):
        near = max(out, key=lambda c: common(c[0][1], where), default=None)
        if near and common(near[0][1], where) >= SAME_CAUSE_SHARE:
            near.append((claim, where, row))
        else:
            out.append([(claim, where, row)])
    return out


def labelled(results, least=0):
    return [(r["claim"], r["places"], r) for r in results if r["claim"] >= least and r.get("places")]


def short(name):
    old = None
    while old != name:
        old, name = name, re.sub(r"<[^<>]*>", "", name)
    return re.sub(r"\(anonymous namespace\)::", "", name)


def told(where):
    out = collections.Counter()
    for n, v in where.items():
        out[short(n)] += v
    return ", ".join(f"{n} {v:.0%}" for n, v in out.most_common(3))


def listed(results):
    for (claim, where, first), *more in causes(labelled(results)):
        also = [f"{r['target']} {c:.3g}" for c, _, r in more]
        yield f"{claim:>15,}  {first['target']:36} {told(where)}" + (f"\n{'':17}and in {len(also)} more: " + ", ".join(also) if also else "")


def main():
    files = [Path(f) for f in sys.argv[1:]]
    rows, bare = [], collections.Counter()
    for f in files:
        results = json.loads(f.read_text())["results"]
        rows += [(claim, where, (f, r)) for claim, where, r in labelled(results, CAUSE_COST)]
        bare[f] = sum(r["claim"] >= CAUSE_COST for r in results) - len(labelled(results, CAUSE_COST))
    found = causes(rows)
    for c in found:
        claim, where, (_, r) = c[0]
        print(f"{claim:>15,}  {r['target']:36} in {len({f for *_, (f, _) in c})} of {len(files)}, {len({r['target'] for *_, (_, r) in c})} targets  {told(where)}")
    for f in files:
        print(f"{sum(any(g == f for *_, (g, _) in c) for c in found)} of {len(found)} causes from {CAUSE_COST:.0e} in {f}" + (f", {bare[f]} results without a label" if bare[f] else ""))


if __name__ == "__main__":
    main()
