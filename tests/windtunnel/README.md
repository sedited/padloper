# Padloper Paired Wind-Tunnel v3

A fast positive-vs-mirror benchmark suite at realistic proportions (`GT ≈ 1.5e8–2.2e8 > CAUSE_COST = 1e8`, `budget = 8e9–1e10` ALU/stateful, `3e9` DRAM) for iterating on `padloper` search algorithms without overfitting to toy cases.

## Design
- **12 Positive ↔ Mirror pairs (`24` adapters):** each positive pathology is paired with a mirror image that looks identical on surface signals (`p1` Scaling, `p2` Thresholds, `p3` Coupling, `p4` Diversity, `p5` Loops, `p6` Topology, `p7` WallTime, `p8` Wide Contention + Harm Detector, `p9` Carrying, `p10` Joint Step + Arg, `p11` One-Shot State Drain vs Cold Spike, `p12` Object-Naming Multi-Step Cycle) so blunt heuristics trigger an `OVERFIT ALERT (pos↑ mir↓)`.
- **Zero-recompile instance rotation (`PADLOPER_PATHO_SEED`):** adapters read `PADLOPER_PATHO_SEED` at runtime to randomize target call indices, modes, threshold windows, and permutations. The runner defaults to 8 seeds (`[1, 2, 3, 4, 101, 102, 103, 104]`); pass `--seeds ...` to override or `--pairs ...` to filter pairs.
- **Independent verification & spread-aware comparison:** every returned program/loop is independently replayed on the compiled `worker` binary (20-round steady replay rejecting skipped rounds for loops; single/steady/warmed `ins + 400*l2` replay for wall time). `--compare` drops single overall averages and classifies each adapter via its mean (`|Δmean| >= max(5.0, 2 * combined_se)`; the median is only shown, because it does not move while most seeds reach 100%) into `Better / Worse / No difference` plus `OVERFIT ALERT (pos↑ mir↓)`.

## Usage
```sh
# Run all 12 pairs × 8 seeds (24 adapters × 8 seeds):
just windtunnel

# Run a single pair × 8 seeds:
just windtunnel --pairs p8

# Verify all 192 GT witnesses (24 adapters × 8 seeds):
python3 tests/windtunnel/run.py --verify-gt --parallel 16 --jobs 1

# Run full 8-seed benchmark and save JSON report:
python3 tests/windtunnel/run.py --parallel 16 --jobs 1 --out baseline.json

# Compare two commits/worktrees using the exact same suite version:
python3 tests/windtunnel/run.py --padloper /path/to/other-worktree --parallel 16 --jobs 1 --out cand.json
python3 tests/windtunnel/run.py --compare tests/windtunnel/results/baseline.json tests/windtunnel/results/cand.json
```

*Boundary:* passing the wind-tunnel filters out regressions and heuristic hacks quickly; changes still need to prove themselves on real targets.
