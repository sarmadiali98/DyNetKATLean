# Silent frontier profile after sharing control edges

The next bottleneck in the cycle without `dup` is running the two initial
silent closures. The early mismatch still avoids snapshot partitioning.
On logical CPU 4, 150 of 301 retained checker stacks were in
`applyFrontier`, compared with 86 in silent preparation and three in
final-packet comparison.

## Inside the frontier

GDB 17.1 took 320 stacks per case using the native executable recorded
in the shared-control-edges manifest. The host denied `perf` access.
The sampler requested interrupts at pseudorandom intervals of 6 to 22 ms
and collected at most 64 frames per sample. Counts below are inclusive
and overlap. Each phase column after the frontier total counts stacks
with both that phase and a frontier frame. Startup, parsing, and output
stacks without a region-check or plan frame were excluded.

| Case | Checker stacks | Frontier stacks | Advancing relations | Merging fragments | Subtracting visited | Difference operation |
|---|---:|---:|---:|---:|---:|---:|
| Cycle without `dup` | 301 | 150 | 50 | 43 | 52 | 22 |
| `e4` vs `e5` | 301 | 103 | 35 | 44 | 14 | 4 |
| `e4` vs `e6` | 304 | 100 | 37 | 42 | 15 | 11 |
| Test commutation after star | 308 | 110 | 30 | 24 | 50 | 24 |

The advancing group matches `RegionSearch_step`. Merging matches
`mergeSuccessors` or `insertDiagram`. The visited group matches
`RegionSearch_novelty` and includes visited lookup, difference, and
emptiness checks. The narrower difference group matches
`RegionSearch_combine` or `SPP_regionCombine`. On the cycle without
`dup`, 30 frontier stacks included `unionDiagram`, and 10 included a
visited lookup helper. Across the whole checker there were 78 merge
stacks, including the 43 with a frontier frame. Tail calls can remove
frames, so the difference between those counts does not give an exact
cost for final regrouping.

Separate breakpoint runs confirmed that the two closures for the cycle
without `dup` made 32 image calls, 44 native entries to `insertDiagram`,
and 18 difference calls under `applyFrontier`. An insertion can recurse
through several keys, so the 44 entries do not count distinct fragments.
For the equivalent cycles, merging appeared more often than novelty
within the frontier. For star commutation, novelty showed up about
twice as often as merging. These samples do not identify a common
single bottleneck across all four cases.
[Stack counts](results/shared-edges-frontier-profile/stack-counts.csv) ·
[Breakpoint counts](results/shared-edges-frontier-profile/breakpoint-counts.csv) ·
[Raw stacks](results/shared-edges-frontier-profile/stacks.jsonl.gz)

The frontier groups each round's successors, subtracts the visited
relation for each control, then appends the fresh fragments to its
visited store. Later novelty checks reconstruct the relation for that
control from the accumulated fragments, and the returned closure is
grouped again. A candidate is to keep one accumulated visited diagram
per control and update it with the fresh fragment. That would make the
current relation available directly at each novelty check. Lean would
need to prove that the keyed store decodes to the same visited relation
and returns the same closure. Include the equivalent cycles and star
commutation in any performance comparison.
[Frontier and novelty](../../packages/NetKATLean/NetKATLean/Full/RegionSearch.lean) ·
[Grouping and closure](../../packages/NetKATLean/NetKATLean/Full/Symbolic.lean)

## Timing replay and provenance

The unchanged shared-control-edges binary was replayed on CPU 4 with
one JVM, 150 KATch warmups per case, and seven samples per engine and
case with no deadline. The saved early-mismatch executable was
unavailable, so this replay measured four engines. The original
paired comparison remains in the shared-control-edges result set.
The new manifest matches the saved binary and pinned KATch JAR hashes,
Lean and Java versions, 20 input hashes, and expected verdicts.
All 560 timed verdicts matched. Parser and checker times are separate.

| Case | Shared edges (ms) | Warmed KATch (ms) |
|---|---:|---:|
| Cycle without `dup` | 0.477 | 0.104 |
| `e4` vs `e5` | 0.668 | 0.502 |
| `e4` vs `e6` | 0.803 | 0.680 |
| Test commutation after star | 1.137 | 1.204 |

[Replay medians](results/shared-edges-frontier-profile/summary.csv) ·
[Replay observations](results/shared-edges-frontier-profile/observations.csv) ·
[Replay manifest](results/shared-edges-frontier-profile/manifest.json)

## Reproduction

Run the timing replay and debugger diagnostics separately. The sampler
ran 30,000 checks for the cycle without `dup` and 22,000 for each
equivalent query. All 96,000 debugger-run verdicts matched. The
breakpoint sample uses one check per case.

```bash
scratch=$(mktemp -d)
bin="$PWD/lean/.lake/build/bin/netkat-full-bench"
evidence=benchmarks/full/results/shared-edges-frontier-profile
python3 benchmarks/full/run.py /path/to/built/KATch "$scratch" --cpu 4 --regions

export DYNETKAT_PROFILE_INPUT="$scratch/inputs/upstream-cycle-delete-dup.postfix"
export DYNETKAT_PROFILE_COUNT=30000
export DYNETKAT_PROFILE_TRIALS="$scratch/cycle.trials.csv"
export DYNETKAT_PROFILE_STACKS="$scratch/cycle.stacks.jsonl"
taskset -c 0-3,5 gdb -q -nx -batch \
  -x benchmarks/full/results/frontier-shared-profile/sample.gdb.py "$bin"
taskset -c 0-3,5 gdb -q -nx -batch -x "$evidence/count-frontier.gdb.py" "$bin"
```
