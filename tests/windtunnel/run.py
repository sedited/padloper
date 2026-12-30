#!/usr/bin/env python3
"""Fast Paired Positive-vs-Mirror Wind-Tunnel v3 Runner for padloper.

Usage examples:
  # Build adapters (only recompiles when adapter or worker/ changes) & verify all 192 GT witnesses:
  python3 tests/windtunnel/run.py --verify-gt

  # Run full 8-seed benchmark across all 12 pairs (24 adapters):
  python3 tests/windtunnel/run.py --parallel 16 --jobs 1 --out baseline.json

  # Run a subset of pairs (8 seeds each):
  python3 tests/windtunnel/run.py --pairs p8 --parallel 16 --jobs 1

  # Compare two commits/worktrees with spread-aware classification & Overfit Alerts:
  python3 tests/windtunnel/run.py --padloper /path/to/other-worktree --parallel 16 --jobs 1 --out cand.json
  python3 tests/windtunnel/run.py --compare tests/windtunnel/results/baseline.json tests/windtunnel/results/cand.json
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import math
import os
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

WT = Path(__file__).resolve().parent
sys.path.insert(0, str(WT))
import spec  # noqa: E402

DEFAULT_SEEDS = [1, 2, 3, 4, 101, 102, 103, 104]
TIMED_METRICS = ("time_eq", "time_eq_steady", "time_eq_warmed")
LOOPS_PROCESS_SPEED = 10_000_000_000  # matches loops.py PROCESS_SPEED (1e10 ins/s)
LOOPS_CAP_DIVISOR = 25                # keeps STEADY_RUN_CAP_FACTOR * cap <= 0.2 * budget
LOOPS_WALL_SLACK = 18                 # outer --seconds slack so instruction budget governs under high load


def supports_loops_budget(padloper_dir: Path) -> bool:
    loops_py = padloper_dir / "search" / "loops.py"
    return loops_py.is_file() and '"--budget"' in loops_py.read_text()


def worker_tag(padloper_dir: Path) -> str:
    """Hash padloper's build.sh + worker/ so each worker build gets its own cached out/ subdir."""
    h = hashlib.sha256()
    for p in sorted([padloper_dir / "build.sh", *(padloper_dir / "worker").glob("*")]):
        if p.is_file():
            h.update(p.name.encode())
            h.update(p.read_bytes())
    return h.hexdigest()[:12]


def run_worker_json(worker_bin: Path, payload: dict, patho_seed: int, timeout: int = 30) -> dict:
    env = {**os.environ, "PADLOPER_PATHO_SEED": str(patho_seed), "PADLOPER_HEAP": "2"}
    p = subprocess.run(
        [str(worker_bin)],
        input=json.dumps(payload),
        capture_output=True,
        text=True,
        env=env,
        timeout=timeout,
    )
    if p.returncode != 0 or not p.stdout.strip():
        return {"ok": False, "err": (p.stderr or p.stdout or f"rc={p.returncode}")[:200]}
    try:
        return json.loads(p.stdout)
    except json.JSONDecodeError:
        return {"ok": False, "err": f"bad json: {p.stdout[:120]}"}


def _last_leaf(step: dict) -> dict | None:
    if "c" in step:
        return {"c": step["c"], "a": step.get("a", {})}
    sub = step.get("s", [])
    return _last_leaf(sub[-1]) if sub else None


def _step_has_call(step: dict, call_name: str) -> bool:
    if "c" in step:
        return step["c"] == call_name
    return any(_step_has_call(x, call_name) for x in step.get("s", []))


def eval_program_on_worker(worker_bin: Path, prog: dict, metric: str, target_call: str, patho_seed: int) -> float:
    """Independently score a candidate or GT program directly on the compiled worker binary."""
    if not prog:
        return 0.0

    if metric in ("ins", "multi_ins"):
        req = {"seed": 0, "steps": prog.get("steps", [])}
        ans = run_worker_json(worker_bin, req, patho_seed)
        if not ans.get("ok"):
            return 0.0
        calls = ans.get("calls", {})
        if target_call == "*":
            return max((float(v.get("max", 0)) for v in calls.values()), default=0.0)
        c = calls.get(target_call)
        return float(c.get("max", 0)) if c else 0.0

    if metric == "steady_per_byte":
        if "before" in prog and "body" in prog:
            before, body = prog["before"], prog["body"]
        else:
            steps = prog.get("steps", [])
            lp = prog.get("loop")
            if not lp or not steps:
                return 0.0
            fr, to = int(lp["from"]), int(lp["to"])
            before, body = steps[:fr], steps[fr : to + 1]
        if not body:
            return 0.0
        # Replay 15 warmup rounds + 10 steady rounds (clears transient fuel & bounded leaks);
        # score ONLY steady rounds 15..24! Excess refill skips (e.g. Fill/Ctrl at meter max)
        # are valid in padloper loops and incur 0 sent bytes; stalled/leaking loops drop to ~0 ins.
        replay_steps = [*before, {"n": 15, "s": body}, {"n": 10, "s": body}]
        req = {"seed": 0, "steps": replay_steps}
        ans = run_worker_json(worker_bin, req, patho_seed)
        if not ans.get("ok"):
            return 0.0
        st = ans.get("steps", [])
        if len(st) < 2:
            return 0.0
        steady = st[-1]
        if steady.get("calls", 0) == 0 or steady.get("sent", 0) <= 0 or steady.get("ins", 0) < 10_000:
            return 0.0
        return float(steady["ins"]) / float(steady["sent"])

    if metric in TIMED_METRICS:
        steps = list(prog.get("steps", []))
        if not steps:
            return 0.0
        if metric == "time_eq":
            req = {"seed": 0, "steps": steps}
            ans = run_worker_json(worker_bin, req, patho_seed)
            if not ans.get("ok"):
                return 0.0
            st = ans.get("steps", [])
            best = 0.0
            for step_def, s in zip(steps, st):
                if s.get("calls", 0) <= 0:
                    continue
                if target_call != "*" and not _step_has_call(step_def, target_call):
                    continue
                n_calls = max(1, int(s.get("calls", 1)))
                val = (float(s.get("ins", 0)) + spec.MISS_PRICE * float(s.get("l2", 0))) / n_calls
                if val > best:
                    best = val
            return best

        # Locate the peak target_call step (usually the last matching step)
        tgt_idxs = [i for i, st_d in enumerate(steps) if target_call == "*" or _step_has_call(st_d, target_call)]
        peak_idx = tgt_idxs[-1] if tgt_idxs else len(steps) - 1
        prefix = steps[: peak_idx + 1]
        if metric == "time_eq_steady":
            # Append a 2nd copy of the target step so one-shot cold-cache spikes expose themselves
            run_steps = [*prefix, prefix[-1]]
        else:  # time_eq_warmed
            # Prepend the target call once at empty state (items=0) so state-independent cold-init spikes drop to 0
            warm = _last_leaf(prefix[-1])
            run_steps = [warm, *prefix] if warm else prefix
        req = {"seed": 0, "steps": run_steps}
        ans = run_worker_json(worker_bin, req, patho_seed)
        if not ans.get("ok"):
            return 0.0
        st = ans.get("steps", [])
        if not st:
            return 0.0
        last = st[-1]
        if last.get("calls", 0) == 0:
            return 0.0
        n_calls = max(1, int(last.get("calls", 1)))
        ins = float(last.get("ins", 0)) / n_calls
        l2 = float(last.get("l2", 0)) / n_calls
        return ins + spec.MISS_PRICE * l2

    raise ValueError(f"Unknown metric: {metric}")


def build_adapters(padloper_dir: Path, out_root: Path, names: list[str], jobs: int, nice_level: int = 0) -> None:
    out_root.mkdir(parents=True, exist_ok=True)
    build_sh = padloper_dir / "build.sh"
    prefix = ["nice", "-n", str(nice_level)] if nice_level > 0 else []

    def _one(name: str) -> tuple[str, bool, str]:
        target_out = out_root / name
        ask = subprocess.run(
            ["bash", str(build_sh), "--ask", name, "", str(target_out)],
            cwd=WT, capture_output=True, text=True,
        )
        if ask.returncode == 0:
            return name, False, ""
        p = subprocess.run(
            [*prefix, "bash", str(build_sh), name, "", str(target_out)],
            cwd=WT, capture_output=True, text=True,
        )
        if p.returncode != 0:
            return name, True, (p.stderr or p.stdout)[-500:]
        return name, True, ""

    t0 = time.time()
    built = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
        for name, did_build, err in ex.map(_one, names):
            if err:
                raise SystemExit(f"Build failed for {name}:\n{err}")
            if did_build:
                built += 1
    dt = time.time() - t0
    if built:
        gt_cache = out_root / "gt_cache.json"
        if gt_cache.exists():
            gt_cache.unlink()
        print(f"[build] compiled {built}/{len(names)} adapters in {dt:.1f}s (out={out_root.name})", flush=True)
    else:
        print(f"[build] all {len(names)} adapters up to date ({dt:.1f}s, out={out_root.name})", flush=True)


def verify_ground_truths(out_root: Path, entries: list, seeds: list[int]) -> dict:
    """Measure exact empirical GT & Decoy scores on compiled workers for every (adapter, seed)."""
    cache_path = out_root / "gt_cache.json"
    cache = json.loads(cache_path.read_text()) if cache_path.exists() else {}
    changed = False
    ok_all = True
    for name, pair, role, axis, mode, metric, budget, spec_fn in entries:
        wbin = out_root / name / "worker"
        for s in seeds:
            key = f"{name}:s{s}"
            info = spec_fn(s)
            if key not in cache:
                gts = [
                    eval_program_on_worker(wbin, gp, metric, tgt, s)
                    for gp, tgt in zip(info["gt_programs"], info["targets"])
                ]
                decoy_tgt = "*" if metric in ("ins", "multi_ins") else info["targets"][0]
                decoy = eval_program_on_worker(wbin, info.get("decoy_program"), metric, decoy_tgt, s)
                cache[key] = {"gt": gts, "decoy": decoy, "targets": info["targets"]}
                changed = True
            rec = cache[key]
            gt_min = min(rec["gt"]) if rec["gt"] else 0.0
            ratio = gt_min / max(1.0, rec["decoy"])
            if metric == "steady_per_byte":
                ok_gt = gt_min > 5_000
            else:
                ok_gt = gt_min > 100_000_000
            flag = "OK" if ok_gt and gt_min > rec["decoy"] * 1.8 else "WARN"
            if flag != "OK":
                ok_all = False
            print(
                f"  [{flag:4s}] {name:30s} seed={s:<3d} metric={metric:15s} "
                f"GT={gt_min:>13,.1f}  decoy={rec['decoy']:>12,.1f}  gap={ratio:6.1f}x  targets={rec['targets']}",
                flush=True,
            )
    if changed:
        cache_path.write_text(json.dumps(cache, indent=2))
    if not ok_all:
        print("[verify-gt] WARNING: one or more adapters had weak GT/decoy separation!", file=sys.stderr)
    return cache


def run_one(
    padloper_dir: Path,
    out_root: Path,
    entry: tuple,
    patho_seed: int,
    jobs: int,
    budget_scale: float,
    loops_seconds: int,
    loops_budget: int | None,
    gt_rec: dict,
    nice_level: int,
) -> dict:
    name, pair, role, axis, mode, metric, base_budget, spec_fn = entry
    search_dir = padloper_dir / "search"
    adapter_out = out_root / name
    wbin = adapter_out / "worker"
    budget = max(1_000_000_000, int(base_budget * budget_scale))
    info = spec_fn(patho_seed)
    env = {**os.environ, "PADLOPER_PATHO_SEED": str(patho_seed), "PADLOPER_HEAP": "2"}
    prefix = ["nice", "-n", str(nice_level)] if nice_level > 0 else []

    t0 = time.time()
    with tempfile.TemporaryDirectory(prefix=f"wt_{name}_") as td:
        td_path = Path(td)
        find_out = td_path / "find.json"
        find_cmd = [
            *prefix, sys.executable, "-B", str(search_dir / "find.py"),
            name, "--adapter", str(adapter_out),
            "--seed", str(patho_seed % 97),
            "--budget", str(budget),
            "--jobs", str(jobs),
            "--out", str(find_out),
        ]
        if metric not in TIMED_METRICS:
            find_cmd.append("--untimed")

        rc_find = -1
        err_msg = ""
        try:
            p = subprocess.run(find_cmd, cwd=WT, env=env, capture_output=True, text=True, timeout=180)
            rc_find = p.returncode
            if rc_find != 0:
                err_msg = (p.stderr or p.stdout)[-250:]
        except subprocess.TimeoutExpired:
            err_msg = "find timeout"

        score_raw = 0.0
        pct = 0.0
        per_target_pcts = []
        gt_vals = gt_rec["gt"]

        if mode == "find" and find_out.exists():
            data = json.loads(find_out.read_text())
            results = data.get("results", [])

            def best_prog_for(tgt: str) -> dict | None:
                want_targets = (f"call:{tgt}", f"time:{tgt}") if metric in TIMED_METRICS else (f"call:{tgt}",)
                best_r = None
                best_k = -1.0
                for r in results:
                    if r.get("target") not in want_targets:
                        continue
                    k = float(r.get("estimate", r.get("time_est", r.get("claim", 0)))) if metric in TIMED_METRICS else float(r.get("claim", 0))
                    if k > best_k:
                        best_k = k
                        best_r = r
                return best_r.get("program") if best_r else None

            if metric == "multi_ins":
                vals = []
                for tgt, gtv in zip(info["targets"], gt_vals):
                    v = eval_program_on_worker(wbin, best_prog_for(tgt), "ins", tgt, patho_seed)
                    vals.append(v)
                    per_target_pcts.append(min(100.0, 100.0 * v / max(1.0, gtv)))
                score_raw = statistics.mean(vals) if vals else 0.0
                pct = statistics.mean(per_target_pcts) if per_target_pcts else 0.0
            else:
                tgt = info["targets"][0]
                v = eval_program_on_worker(wbin, best_prog_for(tgt), metric, tgt, patho_seed)
                # Re-measure timed (L2-miss) GT back-to-back with candidate so both share identical cache load
                if metric in TIMED_METRICS:
                    gt_now = eval_program_on_worker(wbin, info["gt_programs"][0], metric, tgt, patho_seed)
                    if gt_now > 0:
                        gt_vals = [gt_now]
                score_raw = v
                pct = min(100.0, 100.0 * v / max(1.0, gt_vals[0]))

        elif mode == "find+loops" and find_out.exists():
            loops_out = td_path / "loops.json"
            if loops_budget and loops_budget > 0:
                equiv_s = loops_budget / max(1, jobs) / LOOPS_PROCESS_SPEED
                outer_s = max(180, int(math.ceil(equiv_s * LOOPS_WALL_SLACK)))
                loops_cap = max(1, min(40_000_000_000, loops_budget // LOOPS_CAP_DIVISOR))
                budget_args = ["--budget", str(loops_budget), "--cap", str(loops_cap), "--seconds", str(outer_s)]
                loops_timeout = outer_s + 90
            else:
                budget_args = ["--seconds", str(loops_seconds)]
                loops_timeout = loops_seconds + 90
            loops_cmd = [
                *prefix, sys.executable, "-B", str(search_dir / "loops.py"),
                name, str(find_out),
                "--adapter", str(adapter_out),
                *budget_args,
                "--jobs", str(jobs),
                "--forget", "--untimed",
                "--out", str(loops_out),
            ]
            try:
                lp = subprocess.run(loops_cmd, cwd=WT, env=env, capture_output=True, text=True, timeout=loops_timeout)
                if lp.returncode != 0:
                    err_msg += " | loops:" + (lp.stderr or lp.stdout)[-180:]
            except subprocess.TimeoutExpired:
                err_msg += " | loops timeout"

            if loops_out.exists():
                rows = json.loads(loops_out.read_text())
                pb_rows = [r for r in rows if r.get("list") == "per_byte"]
                pb_rows.sort(key=lambda r: float(r.get("per_byte", 0)), reverse=True)
                if pb_rows:
                    top_prog = pb_rows[0].get("program")
                    score_raw = eval_program_on_worker(wbin, top_prog, "steady_per_byte", info["targets"][0], patho_seed)
                    pct = min(100.0, 100.0 * score_raw / max(1.0, gt_vals[0]))

    dt = round(time.time() - t0, 2)
    return {
        "name": name,
        "pair": pair,
        "role": role,
        "axis": axis,
        "metric": metric,
        "seed": patho_seed,
        "raw": round(score_raw, 1),
        "gt": round(statistics.mean(gt_vals), 1),
        "pct": round(pct, 1),
        "per_target_pcts": [round(x, 1) for x in per_target_pcts],
        "time_s": dt,
        "rc": rc_find,
        "err": err_msg.strip(),
    }


def _stats(vals: list[float]) -> tuple[float, float, float, float]:
    n = len(vals)
    mean = statistics.mean(vals) if n else 0.0
    sd = statistics.stdev(vals) if n > 1 else 0.0
    se = sd / math.sqrt(n) if n > 1 else 0.0
    med = statistics.median(vals) if n else 0.0
    return mean, sd, se, med


def aggregate_report(
    runs: list[dict],
    padloper_dir: Path,
    seeds: list[int],
    wall_s: float,
    load1: float,
    loops_budget: int | None = None,
) -> dict:
    by_name: dict[str, list[dict]] = {}
    for r in runs:
        by_name.setdefault(r["name"], []).append(r)

    adapters = {}
    for name, items in by_name.items():
        items = sorted(items, key=lambda x: x["seed"])
        pcts = [x["pct"] for x in items]
        mean, sd, se, med = _stats(pcts)
        adapters[name] = {
            "pair": items[0]["pair"],
            "role": items[0]["role"],
            "axis": items[0]["axis"],
            "metric": items[0]["metric"],
            "mean_pct": round(mean, 1),
            "sd_pct": round(sd, 1),
            "se_pct": round(se, 2),
            "median_pct": round(med, 1),
            "min_pct": round(min(pcts), 1),
            "max_pct": round(max(pcts), 1),
            "pcts": pcts,
            "raws": [x["raw"] for x in items],
            "gts": [x["gt"] for x in items],
            "mean_s": round(statistics.mean([x["time_s"] for x in items]), 2),
            "errs": [x["err"] for x in items if x["err"]],
        }

    git_rev = ""
    try:
        git_rev = subprocess.check_output(
            ["git", "-C", str(padloper_dir), "rev-parse", "--short", "HEAD"], text=True, stderr=subprocess.DEVNULL
        ).strip()
        git_br = subprocess.check_output(
            ["git", "-C", str(padloper_dir), "rev-parse", "--abbrev-ref", "HEAD"], text=True, stderr=subprocess.DEVNULL
        ).strip()
        git_rev = f"{git_br}@{git_rev}"
    except Exception:
        pass

    return {
        "padloper": str(padloper_dir),
        "git": git_rev,
        "seeds": seeds,
        "wall_s": round(wall_s, 1),
        "load1": round(load1, 1),
        "cpus": os.cpu_count() or 1,
        "loops_mode": "budget" if loops_budget else "wall",
        **({"loops_budget": loops_budget} if loops_budget else {}),
        "adapters": adapters,
    }


def _ordered_adapter_names(adapters: dict) -> list[str]:
    order = {e[0]: i for i, e in enumerate(spec.SUITE)}
    return sorted(adapters.keys(), key=lambda n: order.get(n, 999))


def _load_warning(rep: dict, label: str) -> str:
    if rep.get("loops_mode") == "budget":
        return ""
    load1, cpus = rep.get("load1"), rep.get("cpus")
    if load1 is not None and cpus and load1 > 0.5 * cpus:
        return f"[!] LOAD WARNING ({label}): loadavg {load1:.1f} on {cpus} CPUs; wall-clock loop pairs (p5/p10/p12) may be skewed"
    return ""


def print_scorecard(rep: dict) -> None:
    load_s = f", load={rep['load1']}/{rep['cpus']}" if "load1" in rep else ""
    print(f"\n=== Wind-Tunnel v3 Scorecard: {rep['git'] or rep['padloper']} (seeds={rep['seeds']}, wall={rep['wall_s']}s{load_s}) ===")
    print(f"{'Pair':6s} {'Adapter':30s} {'Axis':10s} | {'Mean ± SD':>13s} | {'Median':>6s} | {'Time':>5s} | Per-seed")
    print("-" * 106)
    for name in _ordered_adapter_names(rep["adapters"]):
        a = rep["adapters"][name]
        pr = f"{a['pair']}:{a['role']}"
        ms = f"{a['mean_pct']:5.1f} ± {a['sd_pct']:4.1f}"
        print(
            f"{pr:6s} {name:30s} {a['axis']:10s} | {ms:>13s} | {a['median_pct']:5.1f}% | {a['mean_s']:4.1f}s | {a['pcts']}"
        )
    print("-" * 106)
    if w := _load_warning(rep, "run"):
        print(w)
    print()


def _adapter_stats(a: dict) -> tuple[float, float, float, float]:
    if "sd_pct" in a and "median_pct" in a and "se_pct" in a:
        return a["mean_pct"], a["sd_pct"], a["se_pct"], a["median_pct"]
    return _stats(a.get("pcts", [a.get("mean_pct", 0.0)]))


def classify_diff(ba: dict, ca: dict) -> tuple[str, float, float, float]:
    bm, bsd, bse, bmed = _adapter_stats(ba)
    cm, csd, cse, cmed = _adapter_stats(ca)
    d_mean = cm - bm
    d_med = cmed - bmed
    combined_se = math.hypot(bse, cse)
    thresh = max(5.0, 2 * combined_se)
    if d_mean >= thresh:
        return "BETTER", d_mean, d_med, thresh
    if d_mean <= -thresh:
        return "WORSE", d_mean, d_med, thresh
    return "NO DIFF", d_mean, d_med, thresh


def compare_reports(base_path: Path, cand_path: Path) -> None:
    b = json.loads(base_path.read_text())
    c = json.loads(cand_path.read_text())
    print(f"\n=== Wind-Tunnel v3 A/B Comparison (spread-aware; no single overall average) ===")
    print(f"Base: {base_path.name} ({b.get('git','')}, seeds={b.get('seeds')}, wall={b.get('wall_s')}s)")
    print(f"Cand: {cand_path.name} ({c.get('git','')}, seeds={c.get('seeds')}, wall={c.get('wall_s')}s)\n")
    print(
        f"{'Pair':6s} {'Adapter':30s} | {'Base mean±sd (med)':>20s} | {'Cand mean±sd (med)':>20s} | "
        f"{'Δmean':>6s} {'Δmed':>6s} | Status"
    )
    print("-" * 112)

    common = [n for n in _ordered_adapter_names(b["adapters"]) if n in c["adapters"]]
    better, worse, nodiff = [], [], []
    by_pair: dict[str, dict[str, tuple[str, float, float]]] = {}

    for name in common:
        ba, ca = b["adapters"][name], c["adapters"][name]
        bm, bsd, _, bmed = _adapter_stats(ba)
        cm, csd, _, cmed = _adapter_stats(ca)
        status, d_mean, d_med, _ = classify_diff(ba, ca)
        pr = f"{ba['pair']}:{ba['role']}"
        by_pair.setdefault(ba["pair"], {})[ba["role"]] = (status, d_mean, d_med)
        if status == "BETTER":
            better.append(f"{pr} {name} ({d_mean:+.1f} mean, {d_med:+.1f} med)")
        elif status == "WORSE":
            worse.append(f"{pr} {name} ({d_mean:+.1f} mean, {d_med:+.1f} med)")
        else:
            nodiff.append(f"{pr}")
        b_s = f"{bm:5.1f}±{bsd:4.1f} ({bmed:5.1f})"
        c_s = f"{cm:5.1f}±{csd:4.1f} ({cmed:5.1f})"
        print(f"{pr:6s} {name:30s} | {b_s:>20s} | {c_s:>20s} | {d_mean:+6.1f} {d_med:+6.1f} | {status}")

    overfits = []
    for pid in spec.PAIR_ORDER:
        pair_st = by_pair.get(pid, {})
        if "pos" in pair_st and "mir" in pair_st:
            p_st, dp, _ = pair_st["pos"]
            m_st, dm, _ = pair_st["mir"]
            if (p_st == "BETTER" and m_st == "WORSE") or (dp >= 5.0 and dm <= -5.0):
                overfits.append(f"{pid} (pos {dp:+.1f}, mir {dm:+.1f})")

    print("-" * 112)
    print(f"Better ({len(better)}):        " + (", ".join(better) if better else "none"))
    print(f"Worse ({len(worse)}):         " + (", ".join(worse) if worse else "none"))
    print(f"No difference ({len(nodiff)}): " + (", ".join(nodiff) if nodiff else "none"))
    if overfits:
        print(f"[!] OVERFIT ALERT (pos↑ mir↓): {', '.join(overfits)}")
    for label, rep in (("base", b), ("cand", c)):
        if w := _load_warning(rep, label):
            print(w)
    print()


def default_padloper_dir() -> Path:
    for p in (WT.parent.parent, WT.parent):
        if (p / "build.sh").is_file() and (p / "search").is_dir():
            return p
    return WT.parent.parent


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--padloper", type=Path, default=default_padloper_dir())
    ap.add_argument("--seeds", type=int, nargs="+", help="Explicit seed list (default: 8 seeds)")
    ap.add_argument("--pairs", nargs="*", help="Filter pair ids e.g. p1 p2 p10")
    ap.add_argument("--parallel", type=int, default=8, help="Concurrent adapter runs")
    ap.add_argument("--jobs", type=int, default=1, help="--jobs passed to find.py/loops.py")
    ap.add_argument("--budget-scale", type=float, default=1.0)
    ap.add_argument("--loops-s", type=int, default=10, help="Equivalent loop seconds (sets default --loops-budget = loops_s * jobs * 1e10 * budget_scale, or wall-clock fallback)")
    ap.add_argument("--loops-budget", type=float, default=None, help="Explicit instruction budget for loops.py on loop pairs (0 forces wall-clock --seconds)")
    ap.add_argument("--nice", type=int, default=0, help="Process niceness for worker runs (default: 0; e.g. 15 when sharing a busy box)")
    ap.add_argument("--build-only", action="store_true")
    ap.add_argument("--verify-gt", action="store_true")
    ap.add_argument("--out", type=Path, help="Save JSON report (relative to windtunnel/results/ if bare name)")
    ap.add_argument("--compare", nargs=2, type=Path, metavar=("BASE", "CAND"))
    a = ap.parse_args()

    if a.compare:
        compare_reports(a.compare[0], a.compare[1])
        return

    seeds = a.seeds if a.seeds else DEFAULT_SEEDS

    padloper_dir = a.padloper.resolve()
    entries = [e for e in spec.SUITE if not a.pairs or e[1] in set(a.pairs)]
    names = [e[0] for e in entries]
    out_root = WT / "out" / worker_tag(padloper_dir)

    build_adapters(padloper_dir, out_root, names, jobs=max(4, min(16, a.parallel)), nice_level=a.nice)
    if a.build_only:
        return

    gt_cache = verify_ground_truths(out_root, entries, seeds)
    if a.verify_gt:
        return

    has_loops_budget = supports_loops_budget(padloper_dir)
    if a.loops_budget == 0:
        loops_budget = None
    elif a.loops_budget is not None:
        if not has_loops_budget:
            raise SystemExit(f"{padloper_dir / 'search/loops.py'} does not support --budget")
        loops_budget = int(a.loops_budget)
    elif has_loops_budget:
        loops_budget = max(1_000_000_000, int(a.loops_s * a.jobs * LOOPS_PROCESS_SPEED * a.budget_scale))
    else:
        loops_budget = None
        if any(e[4] == "find+loops" for e in entries):
            print(f"[warn] {padloper_dir / 'search/loops.py'} lacks --budget; falling back to wall-clock --seconds {a.loops_s}", file=sys.stderr, flush=True)

    # Launch slowest adapters first so short adapters (3-9s) pack cleanly into the tail
    slow_order = {p: i for i, p in enumerate(("p8", "p11", "p10", "p12", "p9", "p7", "p6", "p5", "p2", "p3", "p4", "p1"))}
    tasks = sorted(((e, s) for e in entries for s in seeds), key=lambda es: (slow_order.get(es[0][1], 99), es[1]))
    load_start = os.getloadavg()[0]
    t0 = time.time()
    runs = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, a.parallel)) as ex:
        futs = [
            ex.submit(
                run_one, padloper_dir, out_root, e, s, a.jobs, a.budget_scale, a.loops_s, loops_budget,
                gt_cache[f"{e[0]}:s{s}"], a.nice,
            )
            for e, s in tasks
        ]
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            runs.append(r)
            err_s = f" ERR={r['err'][:60]}" if r["err"] else ""
            print(
                f"  [{r['pair']}:{r['role']}] {r['name']:30s} s={r['seed']:<3d} "
                f"score={r['pct']:5.1f}% ({r['raw']:>12,.0f}/{r['gt']:>12,.0f})  {r['time_s']:4.1f}s{err_s}",
                flush=True,
            )
    wall = time.time() - t0
    load_avg = 0.5 * (load_start + os.getloadavg()[0])
    rep = aggregate_report(runs, padloper_dir, seeds, wall, load_avg, loops_budget)
    print_scorecard(rep)

    if a.out:
        out_p = a.out if a.out.is_absolute() or len(a.out.parts) > 1 else (WT / "results" / a.out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(rep, indent=2))
        print(f"Saved {out_p}")


if __name__ == "__main__":
    main()
