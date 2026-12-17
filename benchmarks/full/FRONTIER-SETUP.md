# Sharing frontier closure setup

The adaptive selector chooses frontier closure for both operands of
`dup*` versus its 12-step approximation. Those operands have a silent
domain guard before their duplication logic. After that guard, the
remaining controls have very little silent expansion. The earlier
matrix build shared its prepared control matrix, while the frontier
path rebuilt the deduplicated list of residual controls and computed
its finite saturation bound for every seed set.

I sampled the two saved native executables under GDB on CPU 4, using
160 interrupts at pseudorandom intervals of 6–22 ms per executable.
Each run produced 157 samples outside startup. Counts below are
inclusive and can overlap.

| Stack contains | Before the fix, frontier | Pre-adaptive matrix |
|---|---:|---:|
| Frontier closure call | 95 | 0 |
| Frontier exploration loop | 2 | 0 |
| Native support computation | 28 | 7 |
| Residual-expression equality | 89 | 73 |
| Applying the precomputed matrix | 0 | 27 |

The fix computes the control list and bound during program preparation
and captures them in the function that answers frontier closure
queries. Each query still filters the shared list by the current seed
set and runs the same verified exploration. The Lean certificate for
the prepared function proves it equals the specified closure function,
so `Full.regionCheck_eq_check` continues to apply to every input. The
structural selector and terminal-snapshot single-SPP path use the same
rules as before.

## Reproduction

```bash
(cd lean && lake build netkat-full-bench)
python3 benchmarks/full/run.py /path/to/built/KATch output/frontier-shared \
  --cpu 4 --regions --baseline-regions /path/to/pre-fix/netkat-full-bench
```

The baseline executable is the adaptive checker from the preceding
20-case run. The harness runs 150 warmups per case in one KATch JVM
and records seven samples per engine and case, with no time deadline.

## Paired results

All 700 measured checks across the 20 cases returned the expected verdict.
The run used logical CPU 4 and one OpenJDK 25.0.5.1 JVM. Input hashes match
the preceding adaptive run, and the saved baseline executable's SHA-256
matches that run's manifest.

| Case | Before (ms) | After (ms) | Warmed KATch (ms) |
|---|---:|---:|---:|
| `dup*` vs its 12-step approximation | 1.796 | 0.948 | 1.787 |
| Upstream `e4` vs `e6` | 1.167 | 0.898 | 1.541 |
| Silent chain with 16 possible snapshots | 1.342 | 1.348 | 0.603 |

The target case improved **1.89×**. The checker had lower medians on 18
cases and took **86.5%** of the baseline time at the median across case
ratios. A follow-up profile of 157 post-startup stacks found native support
computation on 10 stacks, compared with 28 before the fix. The optimized
frontier closure function appeared in 21 stacks, and its exploration loop
appeared in three.

[Case medians](results/frontier-shared/summary.csv) · [Raw observations](results/frontier-shared/observations.csv) · [Run manifest](results/frontier-shared/manifest.json)
