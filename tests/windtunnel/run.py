#!/usr/bin/env python3
"""Fast Paired Positive-vs-Mirror Wind-Tunnel Runner for padloper.

Usage examples:
  # Build adapters (only recompiles when adapter or worker/ changes) & verify ground truths:
  python3 tests/windtunnel/run.py --verify-gt --seeds 1 2 101 102

  # Run full 9-pair (18-adapter) dev check (~17-25s in parallel):
  python3 tests/windtunnel/run.py --seeds 1 2 --parallel 9 --jobs 2 --out baseline.json

  # Check unseen validation seeds (zero recompile):
  python3 tests/windtunnel/run.py --seeds 101 102 --parallel 9 --jobs 2 --out val.json

  # Compare another checkout/worktree with automatic Overfit Alerts:
  python3 tests/windtunnel/run.py --padloper /path/to/other-worktree --seeds 1 2 --parallel 9 --jobs 2 --out cand.json
  python3 tests/windtunnel/run.py --compare tests/windtunnel/results/baseline.json tests/windtunnel/results/cand.json
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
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
        # Accept either {"before": [...], "body": [...]} (GT) or padloper program {"steps": [...], "loop": {...}}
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
        # Replay 10 warmup rounds + 10 steady rounds; score ONLY rounds 10..19!
        replay_steps = [*before, {"n": 10, "s": body}, {"n": 10, "s": body}]
        req = {"seed": 0, "steps": replay_steps}
        ans = run_worker_json(worker_bin, req, patho_seed)
        if not ans.get("ok"):
            return 0.0
        st = ans.get("steps", [])
        if len(st) < 2:
            return 0.0
        steady = st[-1]
        if steady.get("calls", 0) == 0 or steady.get("sent", 0) <= 0:
            return 0.0
        # Penalize broken/stalled loops where calls were skipped in steady rounds
        if steady.get("skipped", 0) > 0 and steady.get("ins", 0) < 50_000:
            return 0.0
        return float(steady["ins"]) / float(steady["sent"])

    if metric in ("time_eq", "time_eq_steady"):
        steps = list(prog.get("steps", []))
        if not steps:
            return 0.0
        if metric == "time_eq_steady":
            # Append a second copy of the final step so one-shot cold-cache spikes expose themselves!
            steps = [*steps, steps[-1]]
        req = {"seed": 0, "steps": steps}
        ans = run_worker_json(worker_bin, req, patho_seed)
        if not ans.get("ok"):
            return 0.0
        st = ans.get("steps", [])
        if not st:
            return 0.0
        last = st[-1]
        # Only credit if the final step actually executed target_call without skipping
        if last.get("calls", 0) == 0:
            return 0.0
        # Divide by calls in case step had n > 1
        n_calls = max(1, int(last.get("calls", 1)))
        ins = float(last.get("ins", 0)) / n_calls
        l2 = float(last.get("l2", 0)) / n_calls
        return ins + spec.MISS_PRICE * l2

    raise ValueError(f"Unknown metric: {metric}")


def build_adapters(padloper_dir: Path, out_root: Path, names: list[str], jobs: int) -> None:
    out_root.mkdir(parents=True, exist_ok=True)
    build_sh = padloper_dir / "build.sh"

    def _one(name: str) -> tuple[str, bool, str]:
        target_out = out_root / name
        # Fast check via --ask so unchanged builds cost ~10ms
        ask = subprocess.run(
            ["bash", str(build_sh), "--ask", name, "", str(target_out)],
            cwd=WT, capture_output=True, text=True,
        )
        if ask.returncode == 0:
            return name, False, ""
        p = subprocess.run(
            ["nice", "-n", "15", "bash", str(build_sh), name, "", str(target_out)],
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
            flag = "OK" if (gt_min > 50_000 or (metric == "steady_per_byte" and gt_min > 3_000)) and gt_min > rec["decoy"] * 1.8 else "WARN"
            if flag != "OK":
                ok_all = False
            print(
                f"  [{flag:4s}] {name:28s} seed={s:<3d} metric={metric:15s} "
                f"GT={gt_min:>11,.1f}  decoy={rec['decoy']:>10,.1f}  gap={ratio:5.1f}x  targets={rec['targets']}",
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
    gt_rec: dict,
    use_nice: bool,
) -> dict:
    name, pair, role, axis, mode, metric, base_budget, spec_fn = entry
    search_dir = padloper_dir / "search"
    adapter_out = out_root / name
    wbin = adapter_out / "worker"
    budget = max(1_000_000_000, int(base_budget * budget_scale))
    info = spec_fn(patho_seed)
    env = {**os.environ, "PADLOPER_PATHO_SEED": str(patho_seed), "PADLOPER_HEAP": "2"}
    prefix = ["nice", "-n", "15"] if use_nice else []

    t0 = time.time()
    with tempfile.TemporaryDirectory(prefix=f"wt_{name}_") as td:
        td_path = Path(td)
        find_out = td_path / "find.json"
        # Use --untimed except on WallTime adapters so non-time runs stay ultra fast
        find_cmd = [
            *prefix, sys.executable, "-B", str(search_dir / "find.py"),
            name, "--adapter", str(adapter_out),
            "--seed", str(patho_seed % 97),
            "--budget", str(budget),
            "--jobs", str(jobs),
            "--out", str(find_out),
        ]
        if metric not in ("time_eq", "time_eq_steady"):
            find_cmd.append("--untimed")

        rc_find = -1
        err_msg = ""
        try:
            p = subprocess.run(find_cmd, cwd=WT, env=env, capture_output=True, text=True, timeout=120)
            rc_find = p.returncode
            if rc_find != 0:
                err_msg = (p.stderr or p.stdout)[-250:]
        except subprocess.TimeoutExpired:
            err_msg = "find timeout"

        # Score returned result(s) independently on worker
        score_raw = 0.0
        pct = 0.0
        per_target_pcts = []
        gt_vals = gt_rec["gt"]

        if mode == "find" and find_out.exists():
            data = json.loads(find_out.read_text())
            results = data.get("results", [])

            def best_prog_for(tgt: str) -> dict | None:
                # Prefer highest estimated time (if present) for WallTime, else highest claim
                want_targets = (f"call:{tgt}", f"time:{tgt}") if metric in ("time_eq", "time_eq_steady") else (f"call:{tgt}",)
                best_r = None
                best_k = -1.0
                for r in results:
                    if r.get("target") not in want_targets:
                        continue
                    k = float(r.get("estimate", r.get("time_est", r.get("claim", 0)))) if metric in ("time_eq", "time_eq_steady") else float(r.get("claim", 0))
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
                score_raw = v
                pct = min(100.0, 100.0 * v / max(1.0, gt_vals[0]))

        elif mode == "find+loops" and find_out.exists():
            loops_out = td_path / "loops.json"
            loops_cmd = [
                *prefix, sys.executable, "-B", str(search_dir / "loops.py"),
                name, str(find_out),
                "--adapter", str(adapter_out),
                "--seconds", str(loops_seconds),
                "--jobs", str(jobs),
                "--forget", "--untimed",
                "--out", str(loops_out),
            ]
            try:
                lp = subprocess.run(loops_cmd, cwd=WT, env=env, capture_output=True, text=True, timeout=loops_seconds + 60)
                if lp.returncode != 0:
                    err_msg += " | loops:" + (lp.stderr or lp.stdout)[-180:]
            except subprocess.TimeoutExpired:
                err_msg += " | loops timeout"

            if loops_out.exists():
                rows = json.loads(loops_out.read_text())
                # Score the top-ranked per_byte loop reported by loops.py via 20-round steady replay!
                pb_rows = [r for r in rows if r.get("list") == "per_byte"]
                pb_rows.sort(key=lambda r: float(r.get("per_byte", 0)), reverse=True)
                if pb_rows:
                    # Check top reported loop (if loops.py got fooled by a transient spike at #1, it gets punished!)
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


def aggregate_report(runs: list[dict], padloper_dir: Path, seeds: list[int], wall_s: float) -> dict:
    by_name: dict[str, list[dict]] = {}
    for r in runs:
        by_name.setdefault(r["name"], []).append(r)

    adapters = {}
    for name, items in by_name.items():
        pcts = [x["pct"] for x in items]
        adapters[name] = {
            "pair": items[0]["pair"],
            "role": items[0]["role"],
            "axis": items[0]["axis"],
            "metric": items[0]["metric"],
            "mean_pct": round(statistics.mean(pcts), 1),
            "min_pct": round(min(pcts), 1),
            "pcts": pcts,
            "raws": [x["raw"] for x in items],
            "gts": [x["gt"] for x in items],
            "mean_s": round(statistics.mean([x["time_s"] for x in items]), 2),
            "errs": [x["err"] for x in items if x["err"]],
        }

    pairs = {}
    for pid in spec.PAIR_ORDER:
        pos = next((v for v in adapters.values() if v["pair"] == pid and v["role"] == "pos"), None)
        mir = next((v for v in adapters.values() if v["pair"] == pid and v["role"] == "mir"), None)
        if not pos and not mir:
            continue
        p_score = pos["mean_pct"] if pos else 0.0
        m_score = mir["mean_pct"] if mir else 0.0
        # Harmonic-ish / min-weighted joint pair score: you can't ace a pair by cheating the mirror!
        joint = round((2 * p_score * m_score) / (p_score + m_score), 1) if (p_score + m_score) > 0 else 0.0
        pairs[pid] = {
            "axis": (pos or mir)["axis"],
            "pos_pct": p_score,
            "mir_pct": m_score,
            "joint_pct": joint,
        }

    pos_all = [v["mean_pct"] for v in adapters.values() if v["role"] == "pos"]
    mir_all = [v["mean_pct"] for v in adapters.values() if v["role"] == "mir"]
    joint_all = [v["joint_pct"] for v in pairs.values()]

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
        "summary": {
            "pos_mean": round(statistics.mean(pos_all), 1) if pos_all else 0.0,
            "mir_mean": round(statistics.mean(mir_all), 1) if mir_all else 0.0,
            "joint_mean": round(statistics.mean(joint_all), 1) if joint_all else 0.0,
        },
        "pairs": pairs,
        "adapters": adapters,
    }


def print_scorecard(rep: dict) -> None:
    s = rep["summary"]
    print(f"\n=== Wind-Tunnel Scorecard: {rep['git'] or rep['padloper']} (seeds={rep['seeds']}, wall={rep['wall_s']}s) ===")
    print(f"{'Pair':4s} {'Axis':11s} | {'Positive':>9s} | {'Mirror':>9s} | {'Joint(H)':>9s} | Per-seed Pos / Mir")
    print("-" * 82)
    for pid, pr in rep["pairs"].items():
        pos_a = next((v for v in rep["adapters"].values() if v["pair"] == pid and v["role"] == "pos"), None)
        mir_a = next((v for v in rep["adapters"].values() if v["pair"] == pid and v["role"] == "mir"), None)
        ps = str(pos_a["pcts"]) if pos_a else "-"
        ms = str(mir_a["pcts"]) if mir_a else "-"
        print(f"{pid:4s} {pr['axis']:11s} | {pr['pos_pct']:8.1f}% | {pr['mir_pct']:8.1f}% | {pr['joint_pct']:8.1f}% | {ps} / {ms}")
    print("-" * 82)
    print(f"OVERALL          | {s['pos_mean']:8.1f}% | {s['mir_mean']:8.1f}% | {s['joint_mean']:8.1f}% |\n")


def compare_reports(base_path: Path, cand_path: Path) -> None:
    b = json.loads(base_path.read_text())
    c = json.loads(cand_path.read_text())
    print(f"\n=== Wind-Tunnel A/B Diff ===")
    print(f"Base: {base_path.name} ({b.get('git','')}, seeds={b.get('seeds')}, wall={b.get('wall_s')}s)")
    print(f"Cand: {cand_path.name} ({c.get('git','')}, seeds={c.get('seeds')}, wall={c.get('wall_s')}s)\n")
    print(f"{'Pair':4s} {'Axis':11s} | {'Pos Δ':>15s} | {'Mir Δ':>15s} | {'Joint Δ':>15s} | Flag")
    print("-" * 86)
    overfits, regressions = [], []
    for pid in spec.PAIR_ORDER:
        if pid not in b["pairs"] or pid not in c["pairs"]:
            continue
        bp, cp = b["pairs"][pid], c["pairs"][pid]
        dp = cp["pos_pct"] - bp["pos_pct"]
        dm = cp["mir_pct"] - bp["mir_pct"]
        dj = cp["joint_pct"] - bp["joint_pct"]
        flag = ""
        if dp >= 5.0 and dm <= -5.0:
            flag = "OVERFIT ALERT (pos↑ mir↓)"
            overfits.append(pid)
        elif dp <= -5.0 or dm <= -5.0:
            flag = "REGRESSION"
            regressions.append(pid)
        elif dj >= 5.0 and dm >= -3.0 and dp >= -3.0:
            flag = "CLEAN WIN"
        print(
            f"{pid:4s} {cp['axis']:11s} | {bp['pos_pct']:5.1f}→{cp['pos_pct']:5.1f} ({dp:+5.1f}) "
            f"| {bp['mir_pct']:5.1f}→{cp['mir_pct']:5.1f} ({dm:+5.1f}) "
            f"| {bp['joint_pct']:5.1f}→{cp['joint_pct']:5.1f} ({dj:+5.1f}) | {flag}"
        )
    bs, cs = b["summary"], c["summary"]
    print("-" * 86)
    print(
        f"OVERALL          | {bs['pos_mean']:5.1f}→{cs['pos_mean']:5.1f} ({cs['pos_mean']-bs['pos_mean']:+5.1f}) "
        f"| {bs['mir_mean']:5.1f}→{cs['mir_mean']:5.1f} ({cs['mir_mean']-bs['mir_mean']:+5.1f}) "
        f"| {bs['joint_mean']:5.1f}→{cs['joint_mean']:5.1f} ({cs['joint_mean']-bs['joint_mean']:+5.1f}) |"
    )
    if overfits:
        print(f"\n[!] Overfit alerts on: {', '.join(overfits)}")
    if regressions:
        print(f"[!] Regressions on:    {', '.join(regressions)}")
    if not overfits and not regressions and cs["joint_mean"] > bs["joint_mean"] + 2.0:
        print("\n[OK] Net clean improvement with zero mirror regressions.")


def default_padloper_dir() -> Path:
    for p in (WT.parent.parent, WT.parent):
        if (p / "build.sh").is_file() and (p / "search").is_dir():
            return p
    return WT.parent.parent


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--padloper", type=Path, default=default_padloper_dir())
    ap.add_argument("--seeds", type=int, nargs="+", default=[1, 2])
    ap.add_argument("--pairs", nargs="*", help="Filter pair ids e.g. p1 p2")
    ap.add_argument("--parallel", type=int, default=4, help="Concurrent adapter runs")
    ap.add_argument("--jobs", type=int, default=2, help="--jobs passed to find.py/loops.py")
    ap.add_argument("--budget-scale", type=float, default=1.0)
    ap.add_argument("--loops-s", type=int, default=8, help="Seconds for loops.py on Pair 5")
    ap.add_argument("--no-nice", action="store_true")
    ap.add_argument("--build-only", action="store_true")
    ap.add_argument("--verify-gt", action="store_true")
    ap.add_argument("--out", type=Path, help="Save JSON report (relative to windtunnel/results/ if bare name)")
    ap.add_argument("--compare", nargs=2, type=Path, metavar=("BASE", "CAND"))
    a = ap.parse_args()

    if a.compare:
        compare_reports(a.compare[0], a.compare[1])
        return

    padloper_dir = a.padloper.resolve()
    entries = [e for e in spec.SUITE if not a.pairs or e[1] in set(a.pairs)]
    names = [e[0] for e in entries]
    out_root = WT / "out" / worker_tag(padloper_dir)

    build_adapters(padloper_dir, out_root, names, jobs=max(4, a.parallel))
    if a.build_only:
        return

    gt_cache = verify_ground_truths(out_root, entries, a.seeds)
    if a.verify_gt:
        return

    tasks = [(e, s) for e in entries for s in a.seeds]
    t0 = time.time()
    runs = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, a.parallel)) as ex:
        futs = [
            ex.submit(
                run_one, padloper_dir, out_root, e, s, a.jobs, a.budget_scale, a.loops_s,
                gt_cache[f"{e[0]}:s{s}"], not a.no_nice,
            )
            for e, s in tasks
        ]
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            runs.append(r)
            err_s = f" ERR={r['err'][:60]}" if r["err"] else ""
            print(
                f"  [{r['pair']}:{r['role']}] {r['name']:28s} s={r['seed']:<3d} "
                f"score={r['pct']:5.1f}% ({r['raw']:>10,.0f}/{r['gt']:>10,.0f})  {r['time_s']:4.1f}s{err_s}",
                flush=True,
            )
    wall = time.time() - t0
    rep = aggregate_report(runs, padloper_dir, a.seeds, wall)
    print_scorecard(rep)

    if a.out:
        out_p = a.out if a.out.is_absolute() or len(a.out.parts) > 1 else (WT / "results" / a.out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(rep, indent=2))
        print(f"Saved {out_p}")


if __name__ == "__main__":
    main()
