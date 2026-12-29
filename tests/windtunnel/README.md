# Padloper Paired Wind-Tunnel

A fast (~20s) positive-vs-mirror benchmark suite for iterating on `padloper` search algorithms without overfitting to toy cases.

## Design
- **9 Positive ↔ Mirror pairs (`18` adapters):** each positive pathology is paired with a mirror image that looks identical on surface signals (small-$n$ slope, `cmp` guards, boilerplate edge overlap, cosmetic state jitter, transient loop spikes, chain fast-fail, one-shot cold cache misses, wide multi-cause contention, or rejected carried objects) so blunt heuristics trigger an `OVERFIT ALERT (pos↑ mir↓)`.
- **Zero-recompile instance rotation (`PADLOPER_PATHO_SEED`):** adapters read `PADLOPER_PATHO_SEED` at runtime to randomize target call indices, modes, threshold windows, and permutations. Iterate on dev seeds `1, 2`; verify on unseen seeds `101, 102`.
- **Independent verification:** every returned program/loop is independently replayed on the compiled `worker` binary (20-round steady replay for loops; steady 2nd-call `ins + 400*l2` replay for wall time).

## Usage
```sh
# Run via justfile (dev seeds 1 2):
just windtunnel --out baseline.json

# Unseen validation seeds (zero recompile):
just windtunnel --seeds 101 102 --out val.json

# Compare two commits/worktrees using the exact same suite version:
python3 tests/windtunnel/run.py --padloper /path/to/other-worktree --seeds 1 2 --parallel 9 --jobs 2 --out cand.json
python3 tests/windtunnel/run.py --compare tests/windtunnel/results/baseline.json tests/windtunnel/results/cand.json

# Verify all empirical GT vs decoy gaps:
python3 tests/windtunnel/run.py --verify-gt --seeds 1 2 101 102
```

*Boundary:* passing the wind-tunnel filters out regressions and heuristic hacks quickly; changes still need to prove themselves on real targets.
