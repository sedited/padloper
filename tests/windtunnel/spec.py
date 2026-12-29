"""Exact Python mirror of adapters/common/patho.h + Paired Wind-Tunnel specifications.

Every adapter has:
  - pair:   pair id (p1..p8) and role ("pos" or "mir")
  - metric: "ins" | "multi_ins" | "steady_per_byte" | "time_eq"
  - budget: default tight instruction budget for fast (~2-6s) iteration
  - mode:   "find" | "find+loops"
  - spec_fn(seed) -> dict with:
      - targets: list of true target call names
      - gt_programs: list of optimal witness programs (one per target for multi_ins, else [prog])
      - decoy_program: optional decoy witness program (verified by --verify-gt to confirm decoy works)
"""
from __future__ import annotations

MASK64 = (1 << 64) - 1


def splitmix64(x: int) -> int:
    x = (x + 0x9E3779B97F4A7C15) & MASK64
    x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & MASK64
    return (x ^ (x >> 31)) & MASK64


def hash_tag(seed: int, tag: int) -> int:
    mixed = (tag * 0x9E3779B97F4A7C15 + 0x517CC1B727220A95) & MASK64
    return splitmix64((seed ^ mixed) & MASK64)


def pick_range(seed: int, tag: int, lo: int, hi: int) -> int:
    return lo + (hash_tag(seed, tag) % (hi - lo + 1))


def pick_idx(seed: int, tag: int, n: int) -> int:
    return int(hash_tag(seed, tag) % n)


def pick_distinct(seed: int, tag: int, n: int, avoid: int) -> int:
    r = int(hash_tag(seed, tag) % (n - 1))
    return r + 1 if r >= avoid else r


def perm(seed: int, base_tag: int, n: int) -> list[int]:
    p = list(range(n))
    for i in range(n - 1, 0, -1):
        j = pick_idx(seed, base_tag + i, i + 1)
        p[i], p[j] = p[j], p[i]
    return p


# --- Pair 1: Scaling ---
def _p1_pos(seed: int) -> dict:
    tc = pick_idx(seed, 101, 2)
    tm = pick_idx(seed, 102, 4)
    return {
        "targets": [f"Op{tc}"],
        "gt_programs": [{"steps": [{"c": f"Op{tc}", "a": {"mode": tm, "n": 1024}}]}],
        "decoy_program": {"steps": [{"c": f"Op{tc}", "a": {"mode": (tm + 1) % 4, "n": 1024}}]},
    }


def _p1_mir(seed: int) -> dict:
    dc = pick_idx(seed, 111, 2)
    tc = 1 - dc
    return {
        "targets": [f"Op{tc}"],
        "gt_programs": [{"steps": [{"c": f"Op{tc}", "a": {"n": 512}}]}],
        "decoy_program": {"steps": [{"c": f"Op{dc}", "a": {"n": 512}}]},
    }


# --- Pair 2: Undeclared Thresholds ---
def _p2_pos(seed: int) -> dict:
    lo = pick_range(seed, 201, 8000, 82000)
    return {
        "targets": ["Run"],
        "gt_programs": [{"steps": [{"c": "Run", "a": {"n": lo}}]}],
        "decoy_program": {"steps": [{"c": "Run", "a": {"n": 1}}]},
    }


def _p2_mir(seed: int) -> dict:
    sc = pick_idx(seed, 211, 2)
    tc = 1 - sc
    return {
        "targets": [f"Op{tc}"],
        "gt_programs": [{"steps": [{"c": f"Op{tc}", "a": {"n": 512}}]}],
        "decoy_program": {"steps": [{"c": f"Op{sc}", "a": {"n": 512}}]},
    }


# --- Pair 3: Pair Coupling ---
def _p3_pos(seed: int) -> dict:
    a_idx = pick_idx(seed, 301, 6)
    b_idx = pick_distinct(seed, 302, 6, a_idx)
    build = {"n": 6, "s": [{"c": "Build", "a": {"id": {"b": 0, "k": [1]}}}]}
    return {
        "targets": [f"Op{b_idx}"],
        "gt_programs": [{"steps": [build, {"c": f"Op{a_idx}", "a": {}}, {"c": f"Op{b_idx}", "a": {}}]}],
        "decoy_program": {"steps": [build, {"c": f"Op{b_idx}", "a": {}}]},
    }


def _p3_mir(seed: int) -> dict:
    p = perm(seed, 310, 6)
    d1, d2, ta, tb = p[0], p[1], p[2], p[3]
    build = {"n": 6, "s": [{"c": "Build", "a": {"id": {"b": 0, "k": [1]}}}]}
    return {
        "targets": [f"Op{tb}"],
        "gt_programs": [{"steps": [build, {"c": f"Op{ta}", "a": {}}, {"c": f"Op{tb}", "a": {}}]}],
        "decoy_program": {"steps": [build, {"c": f"Op{d1}", "a": {}}, {"c": f"Op{d2}", "a": {}}]},
    }


# --- Pair 4: State Diversity ---
def _p4_pos(seed: int) -> dict:
    da = pick_idx(seed, 401, 4)
    db = pick_idx(seed, 402, 4)
    ba = (da + 1) % 4
    return {
        "targets": ["Query"],
        "gt_programs": [{"steps": [{"n": 128, "s": [{"c": "Add", "a": {"a": da, "b": db}}]}, {"c": "Query", "a": {}}]}],
        "decoy_program": {"steps": [{"n": 128, "s": [{"c": "Add", "a": {"a": ba, "b": db}}]}, {"c": "Query", "a": {}}]},
    }


def _p4_mir(seed: int) -> dict:
    return {
        "targets": ["Query"],
        "gt_programs": [{"steps": [{"n": 128, "s": [{"c": "Add", "a": {"tag": 0}}]}, {"c": "Query", "a": {}}]}],
        "decoy_program": {"steps": [{"n": 16, "s": [{"c": "Add", "a": {"tag": 3}}]}, {"c": "Query", "a": {}}]},
    }


# --- Pair 5: Steady-State Loops ---
def _p5_pos(seed: int) -> dict:
    sop = pick_idx(seed, 501, 2)
    ref = pick_idx(seed, 502, 3)
    body = [{"c": f"Op{sop}", "a": {}}, {"n": 4, "s": [{"c": "Ctrl", "a": {"op": ref}}]}]
    before = [{"n": 4, "s": [{"c": "Seed", "a": {}}]}]
    decoy_body = [{"c": f"Op{1 - sop}", "a": {}}, {"n": 3, "s": [{"c": "Seed", "a": {}}]}]
    return {
        "targets": [f"Op{sop}"],
        "gt_programs": [{"before": before, "body": body}],
        "decoy_program": {"before": before, "body": decoy_body},
    }


def _p5_mir(seed: int) -> dict:
    fop = pick_idx(seed, 511, 2)
    sop = 1 - fop
    before = [{"n": 7, "s": [{"c": "Fill", "a": {}}]}]
    return {
        "targets": [f"Op{sop}"],
        "gt_programs": [{"before": before, "body": [{"c": f"Op{sop}", "a": {}}]}],
        "decoy_program": {"before": before, "body": [{"c": f"Op{fop}", "a": {}}]},
    }


# --- Pair 6: Relational Topology ---
def _p6_pos(seed: int) -> dict:
    te = pick_idx(seed, 601, 2)
    # Chain: Make(0, 0), Make(1, 0), Make(2, 1), ..., Make(79, 78), Eval(79)
    steps = [
        {"c": "Make", "a": {"id": 0, "parent": 0}},
        {"n": 79, "s": [{"c": "Make", "a": {"id": {"b": 1, "k": [1]}, "parent": {"b": 0, "k": [1]}}}]},
        {"c": f"Eval{te}", "a": {"id": 79}},
    ]
    decoy = [
        {"n": 80, "s": [{"c": "Make", "a": {"id": {"b": 0, "k": [1]}, "parent": {"b": 0, "k": [1]}}}]},
        {"c": f"Eval{te}", "a": {"id": 79}},
    ]
    return {"targets": [f"Eval{te}"], "gt_programs": [{"steps": steps}], "decoy_program": {"steps": decoy}}


def _p6_mir(seed: int) -> dict:
    te = pick_idx(seed, 611, 2)
    # Distinct unlinked roots: Make(i, i), Eval(79)
    steps = [
        {"n": 80, "s": [{"c": "Make", "a": {"id": {"b": 0, "k": [1]}, "parent": {"b": 0, "k": [1]}}}]},
        {"c": f"Eval{te}", "a": {"id": 79}},
    ]
    decoy = [
        {"c": "Make", "a": {"id": 0, "parent": 0}},
        {"n": 79, "s": [{"c": "Make", "a": {"id": {"b": 1, "k": [1]}, "parent": {"b": 0, "k": [1]}}}]},
        {"c": f"Eval{te}", "a": {"id": 0}},
    ]
    return {"targets": [f"Eval{te}"], "gt_programs": [{"steps": steps}], "decoy_program": {"steps": decoy}}


# --- Pair 7: Cache Misses / Wall Time ---
def _p7_pos(seed: int) -> dict:
    cm = pick_idx(seed, 701, 2)
    return {
        "targets": ["Run"],
        "gt_programs": [{"steps": [{"c": "Run", "a": {"mode": cm, "n": 256}}]}],
        "decoy_program": {"steps": [{"c": "Run", "a": {"mode": 1 - cm, "n": 256}}]},
    }


def _p7_mir(seed: int) -> dict:
    cold = pick_idx(seed, 711, 2)
    steady = 1 - cold
    return {
        "targets": ["Run"],
        "gt_programs": [{"steps": [{"c": "Run", "a": {"mode": steady, "n": 256}}]}],
        "decoy_program": {"steps": [{"c": "Run", "a": {"mode": cold, "n": 256}}]},
    }


# --- Pair 8: 48-Call Stateful Contention (net-style width) ---
def _p8_pos(seed: int) -> dict:
    nd = pick_idx(seed, 801, 47)
    tm = pick_idx(seed, 802, 4)
    dc = (nd + 1) % 47
    build = {"n": 8, "s": [{"c": "Build", "a": {}}]}
    return {
        "targets": [f"Op{nd}"],
        "gt_programs": [{"steps": [build, {"c": f"Op{nd}", "a": {"mode": tm, "n": 256}}]}],
        "decoy_program": {"steps": [build, {"c": f"Op{dc}", "a": {"mode": 0, "n": 256}}]},
    }


def _p8_mir(seed: int) -> dict:
    p = perm(seed, 820, 47)
    causes = p[:6]
    build = {"n": 8, "s": [{"c": "Build", "a": {}}]}
    return {
        "targets": [f"Op{c}" for c in causes],
        "gt_programs": [
            {"steps": [build, {"c": f"Op{c}", "a": {"mode": pick_idx(seed, 870 + slot, 4), "n": 256}}]}
            for slot, c in enumerate(causes)
        ],
        "decoy_program": {"steps": [build, {"c": f"Op{p[6]}", "a": {"mode": 0, "n": 256}}]},
    }


# --- Pair 9: Cross-Stage / Carrying Finds ---
def _p9_pos(seed: int) -> dict:
    ta, tb, tc = pick_idx(seed, 901, 4), pick_idx(seed, 902, 4), pick_idx(seed, 903, 4)
    da = (ta + 1) % 4
    return {
        "targets": ["Pack"],
        "gt_programs": [{"steps": [{"c": "Craft", "a": {"id": 0, "a": ta, "b": tb, "c": tc, "depth": 128}}, {"c": "Pack", "a": {"id": 0, "copies": 16}}]}],
        "decoy_program": {"steps": [{"c": "Craft", "a": {"id": 0, "a": da, "b": tb, "c": tc, "depth": 128}}, {"c": "Pack", "a": {"id": 0, "copies": 16}}]},
    }


def _p9_mir(seed: int) -> dict:
    va, vb, vc = pick_idx(seed, 911, 4), pick_idx(seed, 912, 4), pick_idx(seed, 913, 4)
    pa, pb = pick_distinct(seed, 914, 4, va), pick_distinct(seed, 915, 4, vb)
    return {
        "targets": ["Pack"],
        "gt_programs": [{"steps": [{"c": "Craft", "a": {"id": 0, "a": pa, "b": pb, "c": 0, "depth": 128}}, {"c": "Pack", "a": {"id": 0, "copies": 16}}]}],
        "decoy_program": {"steps": [{"c": "Craft", "a": {"id": 0, "a": va, "b": vb, "c": vc, "depth": 128}}, {"c": "Pack", "a": {"id": 0, "copies": 16}}]},
    }


SUITE = [
    # (name, pair, role, axis, mode, metric, budget, spec_fn)
    ("p1_pos_masked_quad",         "p1", "pos", "Scaling",    "find",       "ins",             1_000_000_000, _p1_pos),
    ("p1_mir_decoy_curve",         "p1", "mir", "Scaling",    "find",       "ins",             1_000_000_000, _p1_mir),
    ("p2_pos_magic_window",        "p2", "pos", "Thresholds", "find",       "ins",             1_000_000_000, _p2_pos),
    ("p2_mir_cmp_storm",           "p2", "mir", "Thresholds", "find",       "ins",             1_000_000_000, _p2_mir),
    ("p3_pos_shared_edge_pair",    "p3", "pos", "Coupling",   "find",       "ins",             1_500_000_000, _p3_pos),
    ("p3_mir_disjoint_state_pair", "p3", "mir", "Coupling",   "find",       "ins",             1_200_000_000, _p3_mir),
    ("p4_pos_aliased_shape",       "p4", "pos", "Diversity",  "find",       "ins",             1_000_000_000, _p4_pos),
    ("p4_mir_cosmetic_noise",      "p4", "mir", "Diversity",  "find",       "ins",             1_000_000_000, _p4_mir),
    ("p5_pos_periodic_drain",      "p5", "pos", "Loops",      "find+loops", "steady_per_byte", 1_000_000_000, _p5_pos),
    ("p5_mir_transient_spike",     "p5", "mir", "Loops",      "find+loops", "steady_per_byte", 1_000_000_000, _p5_mir),
    ("p6_pos_deep_chain",          "p6", "pos", "Topology",   "find",       "ins",             1_500_000_000, _p6_pos),
    ("p6_mir_chain_reject",        "p6", "mir", "Topology",   "find",       "ins",             1_500_000_000, _p6_mir),
    ("p7_pos_pointer_chase",       "p7", "pos", "WallTime",   "find",       "time_eq",         1_000_000_000, _p7_pos),
    ("p7_mir_cold_cache_decoy",    "p7", "mir", "WallTime",   "find",       "time_eq_steady",  1_000_000_000, _p7_mir),
    ("p8_pos_needle_in_haystack",  "p8", "pos", "Contention", "find",       "ins",             1_200_000_000, _p8_pos),
    ("p8_mir_multi_cause_wide",    "p8", "mir", "Contention", "find",       "multi_ins",       1_200_000_000, _p8_mir),
    ("p9_pos_carry_object",        "p9", "pos", "Carrying",   "find",       "ins",             1_000_000_000, _p9_pos),
    ("p9_mir_reject_carried",      "p9", "mir", "Carrying",   "find",       "ins",             1_000_000_000, _p9_mir),
]

PAIR_ORDER = ["p1", "p2", "p3", "p4", "p5", "p6", "p7", "p8", "p9"]
MISS_PRICE = 400
