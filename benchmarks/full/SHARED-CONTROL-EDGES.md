# Shared control edges in silent setup

The prepared region checker now extracts the labeled edges of each
residual control once per operand during silent setup. Instruction
collection, silent graph compilation, and the matrix-versus-frontier
selector all consume the same rows. The existing instruction cache
continues to share compiled instructions across rows.

Each extracted row carries an equation to `controlEdges` at its control.
The cached graph-row certificate substitutes that equation and the
existing instruction compilation equation. The selector reads the same
ordered adjacency as `prefersSilentSquaring`, so it makes the same choice.
The resulting `prepareSilentRelations` certificate still equates the
optimized closure to `silentRelations`. Lean rechecked
`Full.regionCheck_eq_check` and the full-history regressions.
[Implementation and certificates](../../packages/NetKATLean/NetKATLean/Full/Symbolic.lean)

One-query breakpoint runs on CPU 4 counted entries to `controlEdges`
from `prepareSilentRelations`. Each case went from three extractions
per prepared control to one. Total counts outside silent setup matched
for these four cases.

| Case | Early-mismatch setup calls | Shared-edge setup calls |
|---|---:|---:|
| Cycle without `dup` | 33 | 11 |
| Equivalent `e4` vs `e5` | 36 | 12 |
| Equivalent `e4` vs `e6` | 54 | 18 |
| Test commutation after star | 30 | 10 |

[Breakpoint counts](results/shared-control-edges/control-edge-counts.csv) ·
[Debugger script](results/shared-control-edges/count-edges.gdb.py)

## Paired timings

The saved comparator matches the hash in the
[early-mismatch manifest](results/early-mismatch/manifest.json).
The replay verified all 20 input hashes and expected verdicts, the pinned
KATch revision and JAR, and the Lean and OpenJDK versions. One KATch JVM
ran 150 warmups per case. Five engines ran sequentially in rotated order
on logical CPU 4 for seven samples per case and engine, with no deadline.
All 700 verdicts matched. Checker medians exclude parsing and process
startup.

| Case | Early mismatch (ms) | Shared edges (ms) | Warmed KATch (ms) |
|---|---:|---:|---:|
| Cycle without `dup` | 0.613 | 0.515 | 0.108 |
| Equivalent `e4` vs `e5` | 0.850 | 0.668 | 0.502 |
| Equivalent `e4` vs `e6` | 0.986 | 0.848 | 1.150 |
| Test commutation after star | 1.254 | 1.200 | 3.264 |
| Equivalent 8-step silent chain | 0.291 | 0.301 | 0.325 |
| Equivalent 16-step silent chain | 0.771 | 0.797 | 0.661 |

The new build had lower medians on 18 of 20 cases, with a median
candidate-to-baseline time ratio of 93.3%. The two slower chain cases
use the single-SPP terminal path, which does not run the modified
silent setup. The 16-step equivalent chain and the cycle without
`dup` still lagged warmed KATch. The comparison covers direct equivalence
on the existing workload.
[Case medians](results/shared-control-edges/summary.csv) ·
[Raw observations](results/shared-control-edges/observations.csv) ·
[Run manifest](results/shared-control-edges/manifest.json)

In a separate native-only repeat, six batches of seven pairs per case
balanced which build ran first. Each sample started a new process on
CPU 4, and all 336 verdicts matched. Median paired times fell by 11.3%
for the cycle without `dup`, 11.7% for `e4` vs `e5`, 11.0% for `e4`
vs `e6`, and 4.2% for star commutation. The new build was faster in
40, 42, 42, and 32 of the 42 pairs, respectively.
[Targeted medians](results/shared-control-edges/targeted-summary.csv) ·
[Targeted observations](results/shared-control-edges/targeted.csv)

```bash
(cd lean && lake build netkat-full-bench)
scratch=$(mktemp -d)
old=/path/to/early-mismatch/netkat-full-bench
new="$PWD/lean/.lake/build/bin/netkat-full-bench"
evidence=benchmarks/full/results/shared-control-edges
python3 benchmarks/full/run.py /path/to/built/KATch "$scratch/replay" \
  --cpu 4 --regions --baseline-regions "$old"
python3 -B "$evidence/repeat-native.py" "$scratch" "$old" "$new"
export DYNETKAT_PROFILE_INPUT="$scratch/replay/inputs/upstream-cycle-delete-dup.postfix"
taskset -c 0-3,5 gdb -q -nx -batch -x "$evidence/count-edges.gdb.py" "$new"
```
