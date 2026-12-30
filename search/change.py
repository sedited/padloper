from __future__ import annotations

import collections
import functools
import itertools
import json
import math
import random

from engine import COST_FIELDS, COST_MARGIN, LARGEST_RUN_DIVISOR, LEAST_FIND_COST, ODD_COST_WEIGHT, SLIGHTLY_MORE, USUAL_COST, Shared, caller, causes, named, weighed
from fill import ROW_ORDER
from recipes import value
from steps import copied_all, finished, is_object, objects

NUMBER_FOLDS, HELD_LAYERS, OBJECT_NUMBER_GAP = (1, 1, 1, 2, 2, 4, 16, 1 << 30), 64, 1000
STATES_AT_ONCE, REFILL_ROUNDS = 8, 4
ADDER_LEVELS, ADDER_FACTOR, LARGEST_REFILL_FACTOR = 8, 8, 8
UNMEASURED_PRICE_FACTOR, NEW_STATE_PRICE_FACTOR = 8, 0.5
PLAIN_CHANGES_SHARE = 0.5
NEGLIGIBLE_LOSS, FULL_METER_WEIGHT = 1e-3, 0.1
LEAST_WEIGHT, GAIN_DECADES = 0.25, 6

State = collections.namedtuple("State", "steps held used adder full meters price odd by costs", defaults=[0, (), {}])


def layers(n, wide):
    return [(j, wide, n // wide) for j in range(min(wide, HELD_LAYERS))] if n >= wide else []


def roles(schema, steps):
    return [q for q in objects(schema, steps) if not isinstance(q[1], dict)]


def view(held):
    return {k: (max(b + s * (n - 1) for b, s, n in l) + 1, l[0][1]) for k, l in held.items() if l}


class Drawn:
    def __init__(self, r, fresh=None):
        self.r, self.fresh = r, fresh
        self.apart, self.fold = fresh is not None or r.random() < 0.5, 1 if fresh else r.choice(NUMBER_FOLDS)
        self.split = self.fold > 1 and r.random() < 0.5

    def __call__(self, i, q, l):
        if q == self.fresh or not self.fresh and self.r.random() < 0.25:
            return None
        return self.r.choice((l[0], l[-1], self.r.choice(l))), not self.fresh and self.r.random() < 0.1


class Plain:
    apart = split = False

    def __init__(self, last, wide):
        self.last, self.fold = last, NUMBER_FOLDS[-1] if wide else 1

    def __call__(self, i, q, l):
        return (l[-((i + self.last) % 2)], False) if q[1] < 0 else None


def wave(schema, r, state, steps, how, fresh=None, need=0):
    held, used = {k: list(l) for k, l in state.held.items()}, dict(state.used)
    every, at, size, new = roles(schema, steps), {}, {}, []
    kinds = list(dict.fromkeys(k for k, _ in every))
    lists = {(of, z["a"][x][0]): longest for z in steps for x, of, longest in schema.objects[z["c"]] if longest and isinstance(z["a"].get(x), list) and z["a"][x]}
    loop = {k: i if how.apart else 0 for i, k in enumerate(kinds)}
    for i, q in enumerate(every):
        l = held.get(q[0])
        old = how(i, q, l) if l else None
        if not old:
            new.append(q)
            continue
        (b, s, n), alone = old
        if alone:
            at[q] = b + s * r.randrange(n), 0, 1, s, 1
        else:
            f = min(how.fold, n)
            f = n // math.ceil(n / min(f, lists[q])) if q in lists else f
            at[q] = b + s * (0 if q in lists else r.randrange(f)), s * f, n // f, s, f
            size[loop[q[0]]] = max(size.get(loop[q[0]], 1), n // f)
    times = 1
    for q in new:
        g = loop[q[0]]
        if q == fresh:
            times = math.ceil(need / size[g]) if g in size else 1
            size[g] = min(need, size.get(g, need))
        if g not in size:
            size[g] = r.choice([n for *_, n in held.get(q[0], ())] or [int(4 ** r.uniform(1, 7))])
    for q in new:
        k, m = q[0], size[loop[q[0]]]
        b = used.get(k, 0)
        at[q] = b, 1, m, 1, 1
        used[k] = b + times * m
        held[k] = (held.get(k, []) + [(b + i * m, 1, m) for i in range(min(times, HELD_LAYERS))])[-HELD_LAYERS:]
    size, out = {**dict.fromkeys(loop.values(), 1), **size}, []
    for z in [z for z in steps if z["c"] not in schema.build or objects(schema, [z])[0] in new]:
        own = roles(schema, [z])
        loops = sorted({loop[q[0]] for q in own if at[q][1]})

        def one(q, longest=0):
            b, s, n, e, f = at[q]
            v = {"b": b, "k": [size[loop[q[0]]] * (q in new)] + [s * (g == loop[q[0]]) for g in loops]}
            if s and n < size[loop[q[0]]]:
                v["m"] = s * n
            return {**v, "n": min(f, longest), "e": e} if longest else v

        a = dict(z["a"])
        for x, of, longest in schema.objects[z["c"]]:
            if a.get(x) not in (None, []) and not isinstance(a[x], dict):
                a[x] = one((of, a[x][0] if longest else a[x]), longest)
        z = {"c": z["c"], "a": a}
        for g in reversed(loops):
            z = {"n": size[g], "s": [z]} if "s" in z or "n" in z else {**z, "n": size[g]}
        out.append(z)
    if how.split:
        for k in kinds:
            held[k] = [(b + s * j, s * f, n // f) for b, s, n in held[k] for f in [min(how.fold, n)] for j in range(min(f, HELD_LAYERS))][:HELD_LAYERS]
    adder = state.adder or ((steps, new[-1]) if new else None)
    return state._replace(steps=state.steps + [{"n": times, "s": out}], held=held, used=used, adder=adder, by=())


class Changes:
    def __init__(self, search):
        self.search, self.e, self.s = search, search.e, search.s
        self.built, self.kept, self.names, self.moves, self.fits, self.most = [], {}, [], {}, {}, collections.Counter()
        self.journal = search.journal
        self.journal.on.update(built=self.keep, moved=self.moved)
        self.sums = Shared({"turn": 0, "paid": 0})
        for state in sorted(search.price.at, key=lambda s: search.price[s]):
            if state and state[3:]:
                continue
            before, body, sizes = search.inside(state, ROW_ORDER)
            self.names.append(state)
            held = {k: layers(*n) for k, n in sizes.items()}
            self.built.append(State(before + body, held, {k: n for k, (n, _) in sizes.items()}, self.adder(state), ({}, {}), None, search.price[state]))
        self.base = len(self.built)

    def adder(self, state):
        if not state:
            return None
        fill = self.search.fills[state[0]]
        steps = (fill if state[2] else fill.twin).adder(self.search.sizes(state))
        own = roles(self.s, steps)
        return (steps, max(own, key=lambda q: (self.s.top[q[0]], q[1]))) if own else None

    def keep(self, state, keys, at=None):
        self.most |= state[State._fields.index("meters")]
        if at is not None:
            self.built[at] = State(*state)
            self.search.price[self.names[at]] = min(self.search.price[self.names[at]], self.built[at].price)
            return
        self.names.append(("built", len(self.built)))
        self.built.append(State(*state))
        for k, v in keys:
            if v > self.kept.get(k, (0,))[0]:
                self.kept[k] = v, len(self.built) - 1
        self.search.price.grow(("built", len(self.built) - 1))
        self.search.states = self.search.plain + self.states()

    def moved(self, rows):
        for by, gain in rows:
            for key in by:
                n, moved = self.moves.get(key, (0, 0))
                self.moves[key] = n + 1, moved + gain

    def low(self, meter):
        return self.most[meter] < self.s.maxima.get(meter, math.inf) / 2

    def gain(self, old, new, costs):
        moved = max((abs(v - old.meters.get(m, 0)) / max(v, old.meters.get(m, 0)) * (1 if self.low(m) else FULL_METER_WEIGHT) for m, v in new.items() if v != old.meters.get(m, 0)), default=0)
        cost_gain = max((math.log10(v / max(USUAL_COST, old.costs.get(c, 0))) for c, v in costs.items() if v > LEAST_FIND_COST), default=0)
        return max(moved / 2, min(1, cost_gain / GAIN_DECADES))

    def pick(self, r):
        call = r.choice(sorted({caller(k) for k in self.kept}))
        return r.choice(sorted(k for k in self.kept if caller(k) == call))

    def states(self):
        return [("built", i) for i in sorted({i for _, i in self.kept.values()})]

    def template(self, steps, last):
        own = objects(self.s, [last])
        return copied_all([z for z in steps if z["c"] in self.s.build and objects(self.s, [z])[0] in own] + [last])

    def weight(self, key):
        n, moved = self.moves.get(key, (0, 0))
        return max(LEAST_WEIGHT, (0.5 + moved) / (1 + n))

    def step(self, r, state, known):
        if state.adder and r.random() < 0.25:
            steps, fresh = state.adder
            return wave(self.s, r, state, steps, Drawn(r, fresh), fresh, max([n for *_, n in state.held.get(fresh[0], ())] or [1]))
        call = r.choices(list(known), [self.weight(c) for c in known])[0]
        text = r.choices(known[call], [self.weight(t) for t in known[call]])[0]
        steps = json.loads(text)
        for z in steps:
            for a in self.s.calls[z["c"]]["args"]:
                if not is_object(a) and r.random() < 0.2:
                    z["a"][a["name"]] = value(self.s, r, a, {}, True)
        return wave(self.s, r, state, steps, Drawn(r))._replace(by=(call, text))

    def plain(self, r, i, known):
        state, seen, ways = self.built[i], set(), []
        for call in sorted(known):
            args = [(x, of, longest) for x, of, longest in self.s.objects[call] if state.held.get(of)]
            sets = [old for n in range(len(args), 0, -1) for old in itertools.combinations(args, n)]
            options = [(a["name"], v) for a in self.s.calls[call]["args"] if a["kind"] == "choice" for v in range(len(a["options"]))] or [()]
            keys = [(*key, option) for option in options for key in itertools.product(sets, (1, 0), (0, 1)) if key[1] <= any(longest for *_, longest in key[0])]
            ways += [(k, call, *key) for k, key in enumerate(keys)]
        for _, *key in sorted(ways, key=lambda w: (-self.weight(w[1:]), w[0], w[1])):
            call, old, wide, last, option = key = tuple(key)
            if (i, key) in self.moves:
                continue
            text = max(known[call], key=lambda t: (self.weight(t), r.random()))
            *steps, z = json.loads(text)
            z["a"].update([option] if option else [])
            for j, x in enumerate(self.s.objects[call]):
                if x in old:
                    z["a"][x[0]] = [~j] if x[2] else ~j
                elif x[2] and state.held.get(x[1]):
                    z["a"][x[0]] = []
            z = wave(self.s, r, state, self.template(steps, z), Plain(last, wide))
            same = json.dumps(z.steps[-1])
            if same in seen:
                self.journal.add("moved", [(((i, key),), 0)])
                continue
            seen.add(same)
            yield z._replace(by=(call, text, key, (i, key)))

    def ask(self, r, i, states, cap, grow, left, probe):
        parent = self.built[i]
        name = named(parent.steps)
        probes = [self.search.probes(r, view(z.held)) if probe else [] for z in states]
        tries = [{"steps": z.steps[len(parent.steps):], "digest": "none", "max_ins": grow, "tries": [{"steps": finished(self.s, p), "digest": "none", "max_ins": max(1, grow // 50), "only": COST_FIELDS} for *_, p in l]} for z, l in zip(states, probes)]
        a = self.e.ask({"steps": parent.steps, "digest": "none", "tries": tries}, min(cap, (COST_MARGIN if parent.meters else UNMEASURED_PRICE_FACTOR) * parent.price) * (not self.e.keeper.has(name)) + min(left, 2 * grow), self.search.limit, state=name)
        out = []
        if not a or a.get("stopped"):
            return out, a["spent"] if a else left
        gains = [0] * len(states)
        for k, (z, l, t) in enumerate(zip(states, probes, a["tries"])):
            if not t.get("ok") or t.get("stopped") or any(s["calls"] == s["skipped"] for s in t["steps"]):
                continue
            got = [(c, x, max(v for v, _ in weighed(k)), p) for (call, x, p), u in zip(l, t.get("tries", ())) if u.get("ok") for c, k in causes(u, [call]).items() if caller(c) == call]
            price, costs = a["setup"] + t["spent"], dict(sorted((c, v) for c, _, v, _ in got))
            gains[k] = self.gain(parent, t["meters"], costs) if parent.meters else 0
            if price <= cap:
                most, used = z.full
                used = used if any(t["meters"][m] < most.get(m, 0) for m in self.s.maxima) else z.used
                out.append((z._replace(full=({m: max(v, most.get(m, 0)) for m, v in t["meters"].items()}, used), meters=t["meters"], price=price, odd=t.get("odd", 0), costs=costs), got))
        self.journal.add("moved", [(z.by, gain) for z, gain in zip(states, gains) if z.by])
        return out, a["spent"]

    def better(self, z, got=()):
        full = 1.1 - 0.1 * self.lost(z)
        keys = [(n, full * v * (ODD_COST_WEIGHT if z.odd else 1)) for n, v in z.meters.items() if self.low(n)] + [(c, full * v) for c, _, v, _ in got if v > LEAST_FIND_COST]
        return [(k, v) for k, v in keys if v > SLIGHTLY_MORE * self.kept.get(k, (0,))[0]]

    def judge(self, z, got):
        with self.journal.lock:
            self.journal.read()
            better = self.better(z, got)
            if not better:
                return []
            self.search.price.ready(z.price)
            self.journal.tell("built", tuple(z), better)
            state, out, best = ("built", len(self.built) - 1), {}, dict(better)
        for c, x, v, p in got:
            if c in best:
                x.root = x.signature() + str(state)
                self.search.put(c, v, (state, ROW_ORDER, x), z.price)
                out[id(x)] = z._replace(steps=z.steps + p, used={k: n + OBJECT_NUMBER_GAP for k, n in z.used.items()})
        return list(out.values())

    def lost(self, z):
        return max(((v - z.meters[m]) / v for m, v in z.full[0].items() if m in self.s.maxima and v), default=0)

    def further(self, x, y):
        most = {m: v for m, v in x.full[0].items() if v > 0.9 * self.s.maxima.get(m, math.inf) and x.meters[m] < y.meters[m] < (1 - NEGLIGIBLE_LOSS) * v}
        return min([1.1 * (v - y.meters[m]) / (y.meters[m] - x.meters[m]) for m, v in most.items()] + [LARGEST_REFILL_FACTOR]) if most else 0

    def raised(self, adder, level):
        steps, fresh = adder
        out = [] if level else [adder]
        for i, z in enumerate(steps if level else ()):
            for a in self.s.calls[z["c"]]["args"]:
                if a["kind"] == "int":
                    new = copied_all(steps)
                    new[i]["a"][a["name"]] = min(a["hi"], max(1, z["a"].get(a["name"], a["lo"])) * ADDER_FACTOR ** level)
                    out += [(new, fresh)] * (new != steps)
        return out

    def refill(self, r, i, z, ask):
        if not z.adder:
            return
        need = self.lost(z) * z.full[1].get(z.adder[1][0], 0)
        for _ in range(REFILL_ROUNDS):
            if need < 1 or self.lost(z) < NEGLIGIBLE_LOSS:
                return
            known = [[self.fits[i]]] if i in self.fits and self.built[i].adder else []
            for adders in itertools.chain(known, (self.raised(z.adder, level) for level in range(ADDER_LEVELS))):
                got = list(ask([wave(self.s, r, z._replace(adder=a), a[0], Drawn(r, a[1]), a[1], math.ceil(need)) for a in adders]))
                new = [(y, g) for y, g in got if any(y.meters[m] != z.meters[m] for m in self.s.maxima)]
                yield from new
                if new:
                    break
            if not new:
                return
            y = min((y for y, _ in new), key=self.lost)
            need, z, self.fits[i] = need * self.further(z, y), y, y.adder

    def work(self, money):
        known, sums, opened = {}, self.sums, self.search.sums
        for call, steps in self.search.source.out:
            for i, z in enumerate(steps):
                if z["c"] not in self.s.outside and z["c"] not in self.s.build:
                    known.setdefault(z["c"], {})[json.dumps(self.template(steps[:i], z))] = None
        known = {call: list(known[call]) for call in sorted(known)}
        most = int(min(money / 10, self.e.budget / LARGEST_RUN_DIVISOR))

        while sums["paid"] < money:
            with sums.lock:
                sums["turn"] += 1
                turn = int(sums["turn"])
            r = random.Random(f"change/{self.search.seed}/{turn}")
            self.journal.read()
            measured = [i for i in range(self.base) if self.built[i].meters is not None]
            if turn <= self.base:
                i = turn - 1
            elif self.kept and r.random() < 0.7:
                i = self.kept[self.pick(r)][1]
            elif measured:
                i = r.choice(measured)
            else:
                return
            old, after = self.built[i], []
            new = old.meters is None
            price = min(old.price, most) if new else old.price
            share = left = min((NEW_STATE_PRICE_FACTOR if new else 10) * price + money / (300 if new else 1000), money - sums["paid"])
            if price > most or not new and share < 2 * price:
                sums.add("paid", most / 1e3)
                continue
            grow = int(price + money / 1e3)
            each = {False: grow, True: share / STATES_AT_ONCE}

            sums.add("paid", share)
            opened.add("open", share)

            def ask(states, probe=False, more=0):
                nonlocal left
                while states and left + more > 0:
                    n = max(1, int((left + more) / each[probe]))
                    got, spent = self.ask(r, i, states[:n], most, grow, left + more, probe)
                    left -= max(spent, share / 1e3)
                    each[probe] = max(1, spent - old.price * (spent > old.price)) / len(states[:n])
                    states = states[n:]
                    yield from got

            if new:
                got = list(ask([old] * (STATES_AT_ONCE // 2), True))
                costs = dict(sorted(x for z, _ in got for x in z.costs.items()))
                self.journal.tell("built", tuple(got[0][0]._replace(costs=costs) if got else old._replace(meters={}, price=math.inf)), (), i)
                old = self.built[i]
                left += min(old.price, share - left) if got else 0
                for g in got:
                    after += self.judge(*g)
                grow = each[False] = int(min(grow, old.price + money / 1e3))
            plain = self.plain(r, i, known) if old.meters else iter(())
            many = max(STATES_AT_ONCE, min(8 * STATES_AT_ONCE, int(self.search.jobs * share / money)))
            overdraw = functools.partial(ask, more=old.price)
            first = [] if new or not old.meters else list(self.refill(r, i, old, overdraw))
            while left > 0 and old.price <= most:
                next_ones = list(itertools.islice(plain, many)) if new or left > PLAIN_CHANGES_SHARE * share else []
                states = next_ones or after + [self.step(r, old, known) for _ in range(many)]
                after = after if next_ones else []
                tried = list(ask(states, True))
                for g in tried:
                    after += self.judge(*g)
                got, first = first, []
                for z, _ in sorted(tried, key=lambda t: self.lost(t[0])):
                    got += self.refill(r, i, z, overdraw) if left > 0 else ()
                self.search.stat.add("changed states", len(tried) + len(got))
                self.journal.read()
                good = [z for z, _ in got if self.better(z) or r.random() < 0.1]
                if good:
                    for g in ask(good, True, old.price):
                        after += self.judge(*g)
            sums.add("paid", -left)
            opened.add("open", -share)
