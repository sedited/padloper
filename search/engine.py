from __future__ import annotations

import collections
import contextlib
import ctypes
import functools
import gc
import hashlib
import itertools
import json
import math
import mmap
import multiprocessing
import os
import pickle
import select
import signal
import socket
import subprocess
import sys
import tempfile
import time
import traceback
from pathlib import Path


ANSWER_FIELDS = ["steps", "calls", "skipped", "ins", "max", "max_step", "max_at", "odd", "whole", "cut", "meters", "shape", "digest", "sent", "loop", "waited", "pass", "looks", "paid", "room"]
TIME_FIELDS = ["kins", "l2", "max_kins", "max_l2"]
COST_FIELDS = [*ANSWER_FIELDS[:10], *TIME_FIELDS]
PRICE = json.loads((Path(__file__).parent / "price.json").read_text())
# fitted to measured times: 409 on the processor in price.json, anything from 300 to 500 fits nearly as well
MISS_INSTRUCTIONS = PRICE["miss"]
TIME_PREFIX, LEAST_TIME_GAIN, LEAST_TIME_LEAD, LEAD_BELOW_CAUSE_COST = "time:", 1.1, 1.25, 2
SHARED_SLOTS, PLACES_PER_CALL, PLACE_BYTES = 1 << 16, 1 << 20, 16
PR_SET_PDEATHSIG, ENDING_TAKES_S = 1, 1
FIRST_TO_END_WITHOUT_MEMORY, ENDED_BY_THE_KERNEL = "1000", "signal 9"
LOST_TO_MEMORY = "THE KERNEL TOOK A PROCESS AWAY, THERE WAS NO MEMORY LEFT"
PART_SEPARATOR, ODD_COST_WEIGHT = "+", 0.5
EXPENSIVE_PART_SHARE, EXPENSIVE_PART_COST, OTHER_EXPENSIVE_PARTS = 0.1, 1e9, 4
CAUSE_COST, COST_CLASS_FACTOR = 1e8, 4
NEGLIGIBLE_COST, USUAL_COST, LEAST_FIND_COST = 1000, 300, 2000
CLEARLY_MORE, SLIGHTLY_MORE = 1.1, 1.05
DEFAULT_BUDGET, UNLIMITED_BUDGET = 3e12, 1e18
LARGEST_RUN_DIVISOR, LARGEST_BATCH_DIVISOR = 25, 10
TRY_SLACK, STATE_SLACK = 1e7, 1e8
READ_AT_ONCE = 1 << 20
SHORT_RUN_CAP, ANY_RUN_CAP, MAKE_CAP = 1e9, 1e13, 1e10
COST_MARGIN, CAP_MARGIN, LOOSE_CAP_MARGIN, COST_GUESS_MARGIN = 1.1, 1.3, 1.5, 1.5
CONFIRM_SEEDS = 1, 2
HIGH_LEVEL_SHARE, LARGE_STATE_CALLS = 0.5, 100
LEARNED_PER_ARGUMENT, LIST_LENGTHS = 4, 3
PR_SET_PDEATHSIG = 1


class Find(collections.namedtuple("Find", "cost spent text skip setup inner odd seeds at rest other")):
    def __new__(cls, cost, spent, program, skip=0, setup=0, inner=None, odd=(), seeds=(), at=(), rest=None, other=None):
        return super().__new__(cls, cost, spent, json.dumps(program), skip, setup, inner, odd, seeds, at, rest, other)

    def __reduce__(self):
        return Find._make, (tuple(self),)

    @property
    def program(self):
        return json.loads(self.text)

    @property
    def ins(self):
        return min(self.cost, self.other or self.cost)

    @property
    def time(self):
        return max(self.cost, self.other or self.cost)

    def again(self, c):
        return self._replace(cost=min(self.cost, c["max"]), inner=c.get("with"), seeds=[self.cost, *c["seeds"]], at=c.get("at", self.at), other=c.get("other"))


class Schema:
    known = {}

    def __init__(self, raw):
        Schema.known[raw["component"]] = self
        self.raw = raw
        self.calls = {c["name"]: {**c, "args": [a for a in c["args"] if not a.get("made_by")]} for c in raw["calls"]}
        self.taken = [(c["name"], a) for c in raw["calls"] for a in c["args"] if a.get("made_by")]
        self.build = [n for n, c in self.calls.items() if "build" in c["trigger"]]
        self.maxima = {m["name"]: m["max"] for m in raw["meters"] if m.get("max")}
        self.tops = sorted(set(self.maxima.values()))
        self.limits = sorted({v for v in raw.get("limits", {}).values() if isinstance(v, int) and v > 0})
        self.sent, self.speed, self.prices, self.triggers = raw["sent"]["name"], raw["sent"]["speed"], raw["prices"], raw["triggers"]
        self.one = self.sent.removesuffix("s")
        self.rates = f"per_{self.one}", "per_second"
        self.outside = {n for n, c in self.calls.items() if not {*self.triggers, "clock", "build"} & set(c["trigger"])}
        self.settings = {n for n, c in self.calls.items() if "setting" in c["trigger"]}
        for b in self.build:
            if not self.calls[b]["args"] or self.calls[b]["args"][0]["kind"] != "id":
                raise SystemExit(f"{raw['component']}: {b} has the trigger build, so its first argument has to be the number of the object that it makes (an id)")
        self.owned = {self.calls[b]["args"][0]["of"] for b in self.build}
        self.top = {}
        for c in self.calls.values():
            for a in c["args"]:
                if is_object(a):
                    self.top[a["of"]] = min(self.top.get(a["of"], 1 << 60), a["hi"])
        self.finish = [{"c": n, "a": {}} for n, c in self.calls.items() if c.get("finish")][:1]
        self.objects = {n: [(a["name"], a["of"], a["max_len"] if a["kind"] == "list" else 0) for a in c["args"] if is_object(a)] for n, c in self.calls.items()}

    def learn(self, rows):
        for call, name, v in rows:
            for a in self.calls.get(call, {"args": ()})["args"]:
                if a["name"] == name and a["kind"] == "int" and a["lo"] <= v <= a["hi"]:
                    a["learned"] = [*(x for x in a.get("learned", ()) if x != v), v][-LEARNED_PER_ARGUMENT:]

    def limit(self, r, a, usual, numbers=None):
        lo, hi = bounds(a)
        return r.choice([*(v for v in (self.limits if numbers is None else numbers) if lo <= v <= hi), *a.get("learned", ())] or [usual])

    def long_list(self, r, a, old=None):
        lo, hi = bounds(a)
        if isinstance(old, dict) and r.random() < 0.5:
            _, n, size, step = read_pattern(old)
            return r.choice([*nearby_lists(a, old), pattern(r.randint(lo, max(lo, hi - (size - 1) * step)), n, size, step)])
        size = min(hi - lo + 1, r.choice([1, 1, 2, 3, hi - lo + 1]))
        if a.get("options") and size == 2:
            step = r.randint(1, hi - lo)
            return pattern(r.randint(lo, hi - step), r.choice(list_lengths(a)), size, step)
        return pattern(r.choice([lo, hi - size + 1, r.randint(lo, hi - size + 1), min(hi - size + 1, self.limit(r, a, lo))]), r.choice(list_lengths(a)), size)

    def apart(self, call):
        return min(self.triggers[t] for t in self.calls[call]["trigger"] if t in self.triggers)

    def __reduce__(self):
        return recall, (self.raw["component"],)


def recall(component):
    return Schema.known[component]


@functools.lru_cache(256)
def made(folder, text, cap):
    r = subprocess.run([str(folder / "worker")], input=json.dumps({**json.loads(text), "digest": "none", "only": ["none"], "make": True, "max_ins": int(cap)}) + "\n", capture_output=True, text=True)
    try:
        a = json.loads(r.stdout.splitlines()[-1])
    except (IndexError, ValueError):
        a = {}
    return [] if a.get("stopped") else a.get("made", []), a.get("spent", 0)


def spelled(folder, program):
    def values(x):
        if isinstance(x, list):
            return [values(y) for y in x]
        if not isinstance(x, dict):
            return x
        if "made_by" not in x:
            return {k: values(y) for k, y in x.items()}
        return made(Path(folder).parent / x["made_by"], json.dumps(x["program"]), MAKE_CAP)[0][x["at"]]["value"]
    text = json.dumps(program, separators=(",", ":"))
    return text if '"made_by":' not in text else json.dumps(values(program), separators=(",", ":"))


def made_by(x):
    inside = x.values() if isinstance(x, dict) else x if isinstance(x, (list, tuple)) else ()
    return set().union({x["made_by"]} if isinstance(x, dict) and "made_by" in x else (), *map(made_by, inside))


def is_object(a):
    return a["kind"] == "id" or a["kind"] == "list" and not a.get("options") and a["of"] != "int"


def bounds(a):
    return (0, len(a["options"]) - 1) if a.get("options") else (a["lo"], a["hi"])


def is_plain_list(a):
    return a["kind"] == "list" and not is_object(a) and a["max_len"] > 1


def list_lengths(a):
    return sorted({max(2, round(a["max_len"] ** (i / LIST_LENGTHS))) for i in range(1, LIST_LENGTHS + 1)})


def pattern(first, length, size=1, step=1):
    return {"b": first, "n": length, **({"e": step, "m": size * step} if size > 1 else {})}


def long_lists(a):
    lo, hi = bounds(a)
    return [v for n in list_lengths(a) for v in (*(pattern(o, n) for o in (range(lo, hi + 1) if a.get("options") else (hi,))), *([pattern(lo, n, hi - lo + 1)] if hi > lo else ()))]


def read_pattern(old):
    step = max(1, old.get("e", 1))
    return old.get("b", 0), max(1, old.get("n", 1)), max(1, old.get("m", step) // step), step


def nearby_lists(a, old):
    b, n, size, step = read_pattern(old)
    half = (size + 1) // 2
    return [pattern(b + first * step, n, half, step) for first in ({0, size - half} if size > 1 else ())] + [pattern(b, longer, size, step) for longer in {min(a["max_len"], 4 * n), a["max_len"]} - {n}]


def names(step):
    return set().union(*map(names, step["s"])) if "s" in step else {step["c"]}


def settings(schema, steps):
    return sorted({n for s in steps for n in names(s)} & schema.settings)


def later(a, setting):
    if not setting or "calls" not in a:
        return a
    n, own = len(setting), set().union(*map(names, setting))
    a["calls"] = {k: c for k, c in a["calls"].items() if k not in own}
    if "whole" in a:
        a["whole"] = {k: l for k, l in a["whole"].items() if k not in own}
    for c in (*a["calls"].values(), *(c for l in a.get("whole", {}).values() for c in l.values())):
        c.update({k: c[k] - n for k in ("max_step", "fair_step") if k in c})
    if "steps" in a:
        a["steps"] = a["steps"][n:]
    if "cut" in a:
        a["cut"] = [a["cut"][0] - n, *a["cut"][1:]]
    return a


def count(step):
    return step.get("n", 1) * (sum(map(count, step["s"])) if "s" in step else 1)


def finished(schema, steps):
    return steps + schema.finish if steps and schema.finish and names(steps[-1]) != {schema.finish[0]["c"]} else steps


def ended(step, at):
    rounds, at = divmod(at, count(step) // step.get("n", 1))
    if rounds or "s" not in step:
        return {**step, "n": rounds + 1}
    inner = []
    for s in step["s"]:
        if at < count(s):
            return {**step, "n": 1, "s": [*inner, ended(s, at)]}
        inner.append(s)
        at -= count(s)


def last_call(step):
    return last_call(step["s"][-1]) if "s" in step else step


def in_turns(items, key):
    turns = collections.defaultdict(list)
    for x in items:
        turns[key(x)].append(x)
    return [x for l in itertools.zip_longest(*turns.values()) for x in l if x]


def lists_of(schema, call):
    sizes = [len(v) if isinstance(v, list) else (v or {}).get("n", 0) for a in schema.calls[call["c"]]["args"] if a["kind"] == "list" for v in [call["a"].get(a["name"])]]
    return tuple(min(n, 2) for n in sizes)


def until(program, call):
    steps = program["steps"][: call["max_step"] + 1]
    return {**program, "steps": [*steps[:-1], ended(steps[-1], call["max_at"])]}


def estimated_time(ins, kernel_ins, misses):
    return ins + kernel_ins + MISS_INSTRUCTIONS * misses


@functools.cache
def warn_of_other_processor():
    try:
        cpu = next((l.partition(":")[2].strip() for l in Path("/proc/cpuinfo").read_text().splitlines() if l.startswith("model name")), "")
    except OSError:
        cpu = ""
    if cpu != PRICE["cpu"]:
        print(f"warning: estimated times are for {PRICE['cpu']}, this is {cpu or 'an unknown processor'}: measure `miss` in search/price.json again", file=sys.stderr, flush=True)


def by_time(target):
    return target.startswith(TIME_PREFIX)


def untimed(target):
    return target.removeprefix(TIME_PREFIX)


def least_time(estimates):
    return min(CAUSE_COST, LEAD_BELOW_CAUSE_COST * max(estimates, default=CAUSE_COST))


def instructions(find):
    return find.get("instructions", find["cost"])


def target_name(t):
    n = caller(t)
    return t if by_time(t) else "call:" + t if PART_SEPARATOR not in t else "step:" + (n if t in (n + PART_SEPARATOR, n + PART_SEPARATOR + n) else t)


def same_execution(target):
    n = untimed(target)
    return {n, n + PART_SEPARATOR + n} if PART_SEPARATOR not in n else {n}


def times(a):
    calls, out = a["calls"], {}
    if a.get("odd") or not any("max_l2" in c for c in calls.values()):
        return out

    def alone(c):
        return estimated_time(c["max"], c.get("max_kins", 0), c.get("max_l2", 0))

    for n, c in calls.items():
        out[n] = alone(c)
    for n, l in a.get("whole", {}).items():
        for part, c in l.items():
            step = (a.get("steps") or [])[c["max_step"]:][:1] or [{}]
            if "l2" not in step[0]:
                continue
            apart = sum(v * alone(calls[k]) / max(1, calls[k]["max"]) if k in calls else v for k, v in c.get("with", {}).items())
            out[n + PART_SEPARATOR + part] = max(c["max"], int(min(estimated_time(c["max"], step[0]["kins"], step[0]["l2"]), apart or c["max"])))
    return out


def with_times(calls, a):
    found, inside = times(a), a.get("whole", {})
    out = {n: {**c, "other": found[n]} if n in found else c for n, c in calls.items()}
    for n, c in calls.items():
        if found.get(n, 0) > LEAST_FIND_COST and n not in inside:
            itself = PART_SEPARATOR in n and n in same_execution(caller(n))
            out[TIME_PREFIX + (caller(n) if itself else n)] = {**c, "max": found[n], "other": c["max"]}
    return out


def most_expensive(a, odd=False):
    calls = {**a["calls"], **{n + PART_SEPARATOR + part: c for n, l in a.get("whole", {}).items() for part, c in l.items()}}
    if odd:
        calls = {n: c for n, c in calls.items() if c["max"] > c.get("fair", c["max"])}
    else:
        calls = with_times({n: {"max": c["fair"], "max_step": c["fair_step"], "max_at": c["fair_at"]} if "fair" in c else c for n, c in calls.items()}, a)
    return {n: c for n, c in calls.items() if "cut" not in a or a["cut"] != [c["max_step"], c["max_at"]]}


def shown(costs):
    order = sorted(costs, key=lambda t: -costs[t])
    near = [t for t in order if costs[t] >= EXPENSIVE_PART_SHARE * costs[order[0]]]
    return {*near, *[t for t in order[len(near):] if costs[t] >= EXPENSIVE_PART_COST][:OTHER_EXPENSIVE_PARTS]}


def listed(out):
    parts = collections.defaultdict(dict)
    for n, l in out.items():
        if PART_SEPARATOR in n:
            parts[caller(n)][n] = l[0].cost
    kept = {n for costs in parts.values() for n in shown(costs)}
    return {n: l for n, l in out.items() if PART_SEPARATOR not in n or n in kept}


def caller(target):
    return target.split(PART_SEPARATOR)[0]


def causes(a, made):
    out = {n: c for n, c in a["calls"].items() if n not in a.get("whole", {}) and n in made}
    return {**out, **{n if part == n else n + PART_SEPARATOR + part: c for n, l in a.get("whole", {}).items() for part, c in l.items()}}


def weighed(c):
    return [(c["fair"], c["fair_step"]), (ODD_COST_WEIGHT * c["max"], c["max_step"])] if "fair" in c else [(c["max"], c.get("max_step"))]


def whole(a):
    return a if a and not a.get("stopped") else None


def shared(n):
    return memoryview(mmap.mmap(-1, 8 * n)).cast("d")


class Shared:
    def __init__(self, start=(), at=None):
        self.at, self.values = dict.fromkeys(start) if at is None else at, shared(SHARED_SLOTS)
        self.lock = multiprocessing.get_context("fork").Lock()
        for i, k in enumerate(start):
            self.at[k] = i
            self[k] = start[k]

    def __getitem__(self, k):
        return self.values[self.at[k]]

    def __setitem__(self, k, v):
        self.values[self.at[k]] = v

    def add(self, k, v):
        with self.lock:
            self[k] += v

    def grow(self, k):
        self.at[k] = len(self.at)

    def ready(self, *values):
        for i, v in enumerate(values, len(self.at)):
            self.values[i] = v


class Journal:
    def __init__(self):
        self.agreed, self.file, self.end, self.seen = {}, tempfile.TemporaryFile(), shared(1), 0
        self.aside, self.aside_end = tempfile.TemporaryFile(), shared(1)
        self.on = {"agreed": self.agreed.__setitem__}
        self.lock = multiprocessing.get_context("fork").RLock()

    def add(self, what, *of):
        raw = pickle.dumps((what, of), -1)
        with self.lock:
            at = int(self.end[0])
            os.pwrite(self.file.fileno(), len(raw).to_bytes(8, "little") + raw, at)
            self.end[0] = at + 8 + len(raw)

    def tell(self, what, *of):
        self.add(what, *of)
        self.read()

    def put(self, value):
        raw = pickle.dumps(value, -1)
        with self.lock:
            at = int(self.aside_end[0])
            os.pwrite(self.aside.fileno(), raw, at)
            self.aside_end[0] = at + len(raw)
        return at, len(raw)

    def get(self, place):
        at, size = place
        return pickle.loads(os.pread(self.aside.fileno(), size, at))

    def read(self):
        end = int(self.end[0])
        if end <= self.seen:
            return
        gc.disable()
        raw, at = memoryview(os.pread(self.file.fileno(), end - self.seen, self.seen)), 0
        self.seen = end
        while at < len(raw):
            n = int.from_bytes(raw[at:at + 8], "little")
            what, of = pickle.loads(raw[at + 8:at + 8 + n])
            self.on[what](*of)
            at += 8 + n
        gc.enable()

    def once(self, key, f):
        self.read()
        if key not in self.agreed:
            with self.lock:
                self.read()
                if key not in self.agreed:
                    self.tell("agreed", key, f())
        return self.agreed[key]


def limited_units():
    at = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().split("::")[-1].strip().lstrip("/")
    limits = [(p, (p / "memory.max").read_text().strip()) for p in (at, *at.parents) if (p / "memory.max").is_file()]
    return [(p, int(v)) for p, v in limits if v != "max"]


def unit():
    own = [int(os.environ["PADLOPER_JOB_ROOM"]) << 20] if "PADLOPER_JOB_ROOM" in os.environ else []
    return min([*own, *(v for _, v in limited_units())], default=None)


def numbers(path):
    return {k.rstrip(":"): int(v) for k, v, *_ in map(str.split, Path(path).read_text().splitlines())}


def memory_left():
    units = [most - int((p / "memory.current").read_text()) + numbers(p / "memory.stat")["inactive_file"] for p, most in limited_units()]
    return min([numbers("/proc/meminfo")["MemAvailable"] << 10, *units])


def taken_by_the_kernel():
    return sum(numbers(p / "memory.events")["oom_kill"] for p, _ in limited_units()[:1])


def room(part):
    most = unit()
    return {**os.environ, **({"PADLOPER_ROOM": str(max(1, int(most / part) >> 20))} if most else {})}


def started(command, **how):
    process = subprocess.Popen(command, **how)
    with contextlib.suppress(OSError):
        Path(f"/proc/{process.pid}/oom_score_adj").write_text(FIRST_TO_END_WITHOUT_MEMORY)
    return process


def exchanged(process, text, lines, until):
    into, out, left, got, there, ways = process.stdin.fileno(), process.stdout.fileno(), memoryview(text.encode()), [], 0, select.poll()
    os.set_blocking(into, False)
    ways.register(out, select.POLLIN)
    ways.register(into, select.POLLOUT)
    while there < lines:
        ready = dict(ways.poll(1000 * max(0, until - time.time()) if until and not got else None))
        if not ready:
            return None
        if out in ready:
            part = os.read(out, READ_AT_ONCE)
            if not part:
                raise ConnectionError
            got.append(part)
            there += part.count(b"\n")
        if into in ready:
            left = left[os.write(into, left):]
            if not left:
                ways.unregister(into)
    return b"".join(got).decode().split("\n")[:lines]


def named(steps, seed=0):
    return hashlib.blake2b(json.dumps([steps, seed]).encode(), digest_size=8).hexdigest()


class Keeper:
    def __init__(self, worker):
        with socket.socket(socket.AF_UNIX) as door:
            door.bind("")
            door.listen(4096)
            self.at, self.folder = door.getsockname(), Path(worker).parent
            self.process = started([str(worker)], stdin=door, env=room(3))
        self.there, self.owner = set(), os.getpid()

    def ask(self, state=None, reach=None, tries=None):
        with socket.socket(socket.AF_UNIX) as s:
            s.connect(self.at)
            s.sendall(state.encode() if tries else b"")
            if not tries:
                s.shutdown(socket.SHUT_WR)
            with s.makefile("rb") as answer:
                new, *there = answer.readline().split()
                self.there = set(map(bytes.decode, there))
                if tries:
                    a = {"ok": True, "stopped": True, "calls": {}, "spent": 0}
                    with contextlib.suppress(ConnectionError, ValueError):
                        for program in [reach, tries] if new == b"1" else [tries]:
                            s.sendall(spelled(self.folder, program).encode() + b"\n")
                        s.shutdown(socket.SHUT_WR)
                        a = json.loads(answer.read())
                    (self.there.discard if a.get("stopped") or not a["ok"] else self.there.add)(state)
                    return a

    def has(self, state):
        return state in self.there

    def close(self):
        if os.getpid() == self.owner:
            self.process.kill()
            self.process.wait()


class Engine:
    setting, folder = (), None

    def __init__(self, folder, budget, jobs, log=print, setting=()):
        warn_of_other_processor()
        self.folder, self.budget, self.jobs, self.log, self.setting = folder, budget, jobs, log, list(setting)
        self.schema = Schema(json.loads((folder / "schema.json").read_text()))
        self.schema.learn(json.loads(os.environ.get("PADLOPER_LEARNED", "[]")))
        self.sums, self.env = Shared({"spent": 0, "held": 0, "runs": 0, "heap": 0, "full": 0, "lost": 0}), room(jobs)
        self.lock = multiprocessing.get_context("fork").RLock()
        self.best, self.workers, self.slots, self.until, self.own, self.cheap = {}, {}, [], None, 0, budget / 1e3
        self.keeper, self.journal = Keeper(folder / "worker"), Journal()
        self.seen = {}
        self.journal.on.update(best=self.keep, seen=self.see)
        self.file = os.memfd_create("places")
        os.ftruncate(self.file, len(self.schema.calls) * PLACES_PER_CALL * PLACE_BYTES)
        self.places = memoryview(mmap.mmap(self.file, 0)).cast("I")

    @functools.cached_property
    def on(self):
        return json.loads(subprocess.run([str(self.folder / "worker"), "--schema"], capture_output=True, text=True, check=True).stdout).get("on", [])

    def behind(self, program):
        return {**program, "steps": [*self.setting, *program["steps"]]} if self.setting else program

    def forget(self):
        self.keeper.close()
        self.keeper = Keeper(self.folder / "worker")

    def check_seeds(self):
        if not self.ask({"steps": [], "seed": 1}, SHORT_RUN_CAP):
            raise SystemExit(f"{self.folder / 'worker'} cannot make its component a second time, which every other seed needs")

    def start(self, exe):
        more = [str(self.file)] if exe == "worker_cov" else []
        return started([str(self.folder / exe), *more], pass_fds=[self.file] * len(more), stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, env=self.env)

    @property
    def spent(self):
        return self.sums["spent"]

    @property
    def runs(self):
        return int(self.sums["runs"])

    def _send(self, exe, program):
        group = program.get("group")
        text = "".join(spelled(self.folder, q) + "\n" for q in ([{"group": len(group)}, *map(self.behind, group)] if group else [self.behind(program)]))
        for _ in range(2):
            try:
                p = self.workers.get(exe) or self.workers.setdefault(exe, self.start(exe))
                got = exchanged(p, text, len(group or [program]), self.until)
                if got is None:
                    self.renew(exe)
                    break
                answers = [later(json.loads(line), self.setting) for line in got]
                return {"ok": True, "spent": sum(a["spent"] for a in answers), "group": answers} if group else answers[0]
            except (OSError, ValueError):
                if p := self.workers.get(exe):
                    with contextlib.suppress(subprocess.TimeoutExpired):
                        self.sums.add("lost", p.wait(ENDING_TAKES_S) == -signal.SIGKILL)
                self.renew(exe)
        return {"ok": False, "spent": 0}

    def renew(self, exe="worker"):
        p = self.workers.pop(exe, None)
        if p:
            if p.returncode is None:
                with contextlib.suppress(ProcessLookupError):
                    os.kill(p.pid, signal.SIGKILL)
            p.wait()
            for pipe in (p.stdin, p.stdout):
                try:
                    pipe.close()
                except OSError:
                    pass

    def hold(self, cap, most):
        while True:
            with self.lock:
                if self.spent + self.sums["held"] + cap <= most:
                    self.sums["held"] += cap
                    return True
                if not self.sums["held"] or self.spent + cap > most:
                    return False
            time.sleep(0.005)

    def ask(self, program, cap, limit=1.0, exe="worker", state=None):
        cap = int(cap)
        if self.until and time.time() > self.until or not self.hold(cap, limit * self.budget):
            return None
        a = {"ok": False, "spent": 0}
        program = {"only": ANSWER_FIELDS if exe != "worker" or "loop" in program else [*ANSWER_FIELDS, "max_l2"], **program, "max_ins": cap}
        try:
            if state:
                reach = {k: v for k, v in program.items() if k != "tries"} | {"only": ANSWER_FIELDS}
                a = later(self.keeper.ask(state, self.behind(reach), {"only": program["only"], "steps": [], "tries": program["tries"]}), self.setting)
            else:
                a = self._send(exe, program)
        finally:
            self.own += a.get("spent", 0)
            with self.lock:
                self.sums["held"] -= cap
                self.sums["spent"] += a.get("spent", 0)
                self.sums["runs"] += 1
                for b in (a, *a.get("tries", ())):
                    self.sums["heap"] = max(self.sums["heap"], b.get("heap", 0))
                    self.sums["full"] += b.get("full", False)
                    self.sums["lost"] += b.get("err") == ENDED_BY_THE_KERNEL
        if not a.get("ok"):
            return None
        if exe == "worker":
            self.record(program, a, a.get("setup", a["spent"]))
        return a

    def record(self, program, a, spent, before=(), setup=0):
        steps, own = [*before, *program["steps"]], [i for i, s in enumerate(a.get("steps", ())) if s.get("odd")]
        own = [len(before) + i for i in own] if a.get("odd", 0) == sum(a["steps"][i]["odd"] for i in own) else ()
        for (n, odd), c in [((n, odd), c) for odd in (False, True) for n, c in most_expensive(a, odd).items()]:
            at = len(before) + c.get("max_step", 0)
            kind = None if odd or c["max"] < CAUSE_COST or n in self.schema.build or by_time(n) else (n, " ".join(sorted(names(steps[at - 1]))) if at else "", int(math.log(c["max"], COST_CLASS_FACTOR)), lists_of(self.schema, last_call(ended(steps[at], c.get("max_at", 0)))))
            new = kind and c["max"] > SLIGHTLY_MORE * (self.seen[kind].cost if kind in self.seen else 0)
            if new or untimed(n) not in self.schema.build and c["max"] and self.worth((n, odd), c["max"], spent):
                run = {"steps": steps, "digest": "none"}
                if not any(names(s) & self.schema.outside for s in steps[:at]):
                    short = until(run, {**c, "max_step": at}) if a.get("stopped") or a.get("odd") else run
                    rest = json.dumps(steps[at]) if a.get("stopped") and not a.get("odd") and count(short["steps"][at]) < count(steps[at]) else None
                    find = Find(c["max"], spent, short, len(before), setup, None, [i for i in own if i <= at] if odd else (), at=(at, c["max_at"]), rest=rest, other=c.get("other"))
                    self.note((n, odd), find)
                    if new:
                        self.journal.add("seen", kind, find)
        for q, b in zip(program.get("tries", ()), a.get("tries", ())):
            if b.get("ok"):
                self.record(q, b, spent + b["spent"], steps, spent)

    def finds(self, odd=False):
        return listed({n: l for (n, x), l in self.best.items() if x == odd and l and not by_time(n)})

    def slowest(self, confirmed):
        plain, slow = self.finds(), listed({n: l for (n, x), l in self.best.items() if not x and l and by_time(n)})

        def needed(n):
            same = {*same_execution(n), untimed(n).split(PART_SEPARATOR)[-1]}
            others = [*(plain[m][0] for m in same if m in plain), *(confirmed[m] for m in same if m in confirmed)]
            return max([least, *(LEAST_TIME_LEAD * f.time for f in others)])
        least = least_time(f.time for f in confirmed.values())
        return {n: (l, needed(n)) for n, l in slow.items() if l[0].cost > needed(n)}

    def kept(self, finds):
        l = sorted(finds, key=lambda t: -t.cost)
        cheap = next((t for t in l if t.spent <= self.cheap), l[0])
        return l[:4] if any(t is cheap for t in l[:4]) else [*l[:3], cheap]

    def worth(self, call, cost, spent):
        l = self.best.get(call, ())
        if len(l) == 4 and cost <= l[-1].cost:
            return spent <= self.cheap and all(t.spent > self.cheap for t in l)
        new = Find(cost, spent, None)
        return any(t is new for t in self.kept([*l, new]))

    def note(self, call, new):
        self.journal.read()
        if self.worth(call, new.cost, new.spent):
            self.journal.tell("best", call, new)

    def see(self, kind, new):
        if kind not in self.seen or new.cost > self.seen[kind].cost:
            self.seen[kind] = new

    def keep(self, call, new):
        l = [t for t in self.best.get(call, ()) if t.text != new.text or t.cost >= new.cost]
        if not any(t.text == new.text for t in l):
            self.best[call] = self.kept([*l, new])

    def child(self, f, n, to, at):
        good, slot = False, self.slots[at]
        ctypes.CDLL(None).prctl(PR_SET_PDEATHSIG, signal.SIGKILL)
        try:
            self.jobs, self.workers, self.slots = max(1, self.jobs // n), dict(slot), []
            raw = pickle.dumps(f(), -1)
            with open(to, "wb") as pipe:
                pipe.write(raw)
            good = True
        except BaseException:
            traceback.print_exc()
        finally:
            try:
                self.workers = {k: p for k, p in self.workers.items() if p is not slot.get(k)}
                self.close()
            finally:
                os._exit(not good)

    def fork(self, f, n):
        parts, out = [], []
        self.slots += [{} for _ in range(n - len(self.slots))]
        for i, slot in enumerate(self.slots[:n]):
            if "worker" not in slot or slot["worker"].poll() is not None:
                slot["worker"] = self.start("worker")
            source, to = os.pipe()
            pid = os.fork()
            if not pid:
                self.child(f, n, to, i)
            os.close(to)
            parts.append((pid, source))
        for pid, source in parts:
            with open(source, "rb") as pipe:
                raw = pipe.read()
            if not raw:
                raise RuntimeError("a process of the search ended early" + f": {LOST_TO_MEMORY}" * (os.waitpid(pid, 0)[1] == signal.SIGKILL))
            gc.disable()
            out.append(pickle.loads(raw))
            gc.enable()
        for pid, _ in parts:
            os.waitpid(pid, 0)
        self.journal.read()
        return out

    def map(self, f, items, each=1):
        items = list(items)
        n = min(max(1, self.jobs // each), len(items))
        if n < 2:
            return [f(x) for x in items]
        left = turns(range(len(items)))
        done = {i: x for part in self.fork(lambda: [(i, f(items[i])) for i in left], n) for i, x in part}
        return [done[i] for i in range(len(items))]

    def aside(self, f, items):
        def one(item):
            self.renew()
            return f(item)
        return self.map(one, items)

    def told(self):
        return f"highest heap of one run {self.sums['heap'] / 1e6:,.0f} MB" + (f"; {self.sums['full']:.0f} RUNS WERE STOPPED BECAUSE THE UNIT HAD HARDLY ANY MEMORY LEFT" if self.sums["full"] else "") + (f"; {self.sums['lost']:.0f} runs lost: {LOST_TO_MEMORY}" if self.sums["lost"] else "")

    def close(self):
        for self.workers in (*self.slots, self.workers):
            for exe in list(self.workers):
                self.renew(exe)
        self.keeper.close()


def turns(items):
    items, at, lock = list(items), shared(1), multiprocessing.get_context("fork").Lock()

    def left():
        while True:
            with lock:
                i = int(at[0])
                at[0] += 1
            if i >= len(items):
                return
            yield items[i]
    return left()
