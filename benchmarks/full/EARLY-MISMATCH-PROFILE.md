# Region search after early mismatch detection

The cycle without `dup` spends most of its remaining native checker
samples preparing or running its two initial silent closures. The
equivalent cycle comparisons still perform the same number of closure,
partition, and final-comparison calls in both builds. Their slowdowns
reproduced, but the profiles do not isolate a specific operation that
accounts for them.

## Cycle without dup

GDB captured 320 stacks per case and build on logical CPU 4. The host
denied access to `perf` events. The debugger requested interruptions
6 to 22 ms apart using seed 20261217 and took up to 64 frames per stack.
It sampled the two unchanged executables from the earlier paired run.
The counts below are inclusive. They measure where frames appeared in
the sampled stacks and do not measure operation durations.

| Frame group on the cycle without `dup` | Guarded ingress | Early mismatch |
|---|---:|---:|
| Checker stacks retained | 305 | 308 |
| Preparing silent relations | 76 | 119 |
| Applying a silent frontier closure | 129 | 139 |
| Grouped silent exploration | 126 | 136 |
| Constructing the accepting relation | 2 | 1 |
| Comparing final-packet relations | 2 | 2 |
| Partitioning successor snapshots | 33 | 0 |

A separate one-query breakpoint run counted two calls to
`prepareSilentRelations` and two to `applyFrontier` in the early-mismatch
build. The guarded-ingress build also prepared both sides once, then called
`applyFrontier` six times. Both builds compared final-packet relations once.

The preparation stacks include computing silent controls, extracting
control edges, and choosing matrix or frontier closure. During frontier
exploration, 39 of the 139 cycle stacks also contained `mergeSuccessors`
and 59 contained novelty subtraction. The implementation derives
control edges while gathering instructions, while building graph rows,
and again when selecting a strategy. Sharing the extracted control graph
is a candidate for removing setup work. Both comparison samples were in
diagonal-region construction. That sample count is too
small to estimate the comparison's cost separately or to justify
prioritizing it over silent setup and exploration.
[Silent preparation and closure](../../packages/NetKATLean/NetKATLean/Full/Symbolic.lean) ·
[Final-packet comparison](../../packages/NetKATLean/NetKATLean/Full/Regions.lean) ·
[Stack counts](results/early-mismatch-profile/stack-summary.csv) ·
[Raw stacks](results/early-mismatch-profile/stacks.jsonl.gz)

## Equivalent cycles and star commutation

The full 20-case replay used the same guarded-ingress and early-mismatch
binary hashes, workload hashes, expected verdicts, and pinned KATch JAR
as the earlier run. It warmed a single OpenJDK 25.0.5.1 JVM with 150
checks per case, then rotated five engines sequentially on CPU 4 and
recorded seven samples per engine and case with no deadline. All 700
verdicts matched.

To check repeatability at finer resolution, a separate native-only run
made six batches of seven pairs per case. Each sample used a fresh
process, interleaved the four queries, and balanced which build ran
first. All 336 verdicts matched. The last column counts batches where
the median of the early-mismatch to guarded-ingress paired ratios
exceeded one.

| Case | Original paired run old / new (ms) | Full replay old / new (ms) | Targeted median paired change | Slower batches |
|---|---:|---:|---:|---:|
| Cycle without `dup` | 0.749 / 0.593 | 0.722 / 0.588 | −20.2% | 0 / 6 |
| Equivalent cycle `e4` vs `e5` | 0.661 / 0.728 | 0.682 / 0.731 | +6.4% | 6 / 6 |
| Equivalent cycle `e4` vs `e6` | 0.880 / 0.934 | 0.897 / 0.936 | +4.2% | 6 / 6 |
| Test commutation after star | 1.104 / 1.233 | 1.152 / 1.165 | +4.3% | 5 / 6 |

The early-mismatch build was faster in all 42 targeted pairs for the
cycle without `dup`. It was faster in 4, 8, and 11 of 42 pairs for the
three equivalent cases, respectively. The two cycle regressions are
consistent across batches. The star-commutation regression is smaller
and more variable than the original 11.7% run-level difference.
[Replay summary](results/early-mismatch-profile/summary.csv) ·
[Replay observations](results/early-mismatch-profile/observations.csv) ·
[Replay manifest](results/early-mismatch-profile/manifest.json) ·
[Targeted summary](results/early-mismatch-profile/targeted-summary.csv) ·
[Raw targeted timings](results/early-mismatch-profile/targeted.csv)

| Equivalent query | Silent frontier calls, each build | Partition calls, each build | Final comparisons, each build |
|---|---:|---:|---:|
| `e4` vs `e5` | 6 | 3 | 3 |
| `e4` vs `e6` | 6 | 3 | 3 |
| Test commutation after star | 8 | 4 | 5 |

The new build's stacks showed thunk frames on 75, 77, and 93 samples for
the three equivalent queries. None stopped in a thunk runtime function.
The thunk was on the stack while other work ran, so its presence alone
does not attribute the slowdown to thunk dispatch. Snapshot partitioning
appeared on 70 versus 73, 72 versus 75, and 91 versus 84 samples. Final
comparison appeared on 7 versus 5, 7 versus 5, and 16 versus 6. Neither
phase gained calls or showed a consistent increase in sample counts.
The measured differences could involve evaluation order, allocations or
cache locality. Isolating those effects would require a controlled change
to the plan representation or evaluation order.
[Breakpoint counts](results/early-mismatch-profile/breakpoint-counts.csv)

## Reproduction details

Run the timed replay, the native-only batches, and the debugger
diagnostics separately. Verify the two local executable hashes against
the replay manifest. The breakpoint diagnostics use one check per case
and build. The sampling runs use 22,000 checks per case and build, with
all 176,000 debug-run verdicts checked separately from the timed results.
The stack summary retains samples with a frame containing `regionCheck`,
`regionControlCheck`, `checkPlan`, `preparePlan`, or `cachedSearch`.
Tail calls can remove the caller frame. The comparison group matches
`agreesAt` and `SPP_same`. The snapshot partition group matches
`partitionTransitions`, `regions`, `dupRelations`, and `rawDupRelations`
in Full NetKAT frame names.

```bash
root=$(mktemp -d)
old=/path/to/guarded-ingress/netkat-full-bench
new="$PWD/lean/.lake/build/bin/netkat-full-bench"
evidence=benchmarks/full/results/early-mismatch-profile
python3 benchmarks/full/run.py /path/to/built/KATch "$root/replay" \
  --cpu 4 --regions --baseline-regions "$old"
python3 -B "$evidence/repeat-native.py" "$root" "$old" "$new"

export DYNETKAT_PROFILE_INPUT="$root/replay/inputs/upstream-cycle-delete-dup.postfix"
export DYNETKAT_PROFILE_COUNT=22000
export DYNETKAT_PROFILE_TRIALS="$root/cycle.trials.csv"
export DYNETKAT_PROFILE_STACKS="$root/cycle.stacks.jsonl"
taskset -c 0-3,5 gdb -q -nx -batch \
  -x benchmarks/full/results/frontier-shared-profile/sample.gdb.py "$new"
taskset -c 0-3,5 gdb -q -nx -batch -x "$evidence/count-work.gdb.py" "$new"
```
