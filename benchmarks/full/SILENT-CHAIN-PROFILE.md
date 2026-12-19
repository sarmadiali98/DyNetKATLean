# Profiling the frontier-shared checker

The two 16-step silent-chain cases and the upstream cycle with its `dup`
removed had the three largest absolute gaps to KATch in the saved
frontier-shared run. Both chains use the single-SPP terminal-snapshot
path. The cycle uses the region search with grouped silent frontier closure.
The profiles point to different work in those paths.

## Timings on CPU 4

The replay used the native executable whose SHA-256 matches the
frontier-shared manifest. The paired Lean comparator was the same saved
adaptive executable used in that run. The KATch commit, JAR, OpenJDK version,
20 input hashes, and expected verdicts matched the manifest. The harness
warmed one JVM with 150 checks per case, rotated five engines on logical
CPU 4, and recorded seven samples per engine and case with no deadline.
All 700 measured verdicts matched. Parser and checker observations are
recorded separately.

| Case | Saved Lean / KATch (ms) | Replay Lean / KATch (ms) |
|---|---:|---:|
| `silent-chain-16` | 1.348 / 0.603 | 1.395 / 1.237 |
| `silent-chain-missing-16` | 1.343 / 0.676 | 1.393 / 0.654 |
| `upstream-cycle-delete-dup` | 0.731 / 0.170 | 0.721 / 0.112 |
| `upstream-test-reachable-history` | 0.466 / 0.508 | 0.475 / 0.238 |
| `upstream-small-dup-vs-same-output` | 0.210 / 0.076 | 0.228 / 0.094 |
| `guard-blocks-snapshot` | 0.178 / 0.077 | 0.181 / 0.163 |

With identical executables, the equivalent 16-step chain's measured gap
fell from 0.746 ms to 0.158 ms. The missing-snapshot chain and the cycle
still had gaps of 0.739 ms and 0.609 ms. Lean had lower medians on 8 of 20
cases in the replay and 10 of 20 in the saved run. The replay is a
repeatability check for the saved results. Its timing differences do not
establish an implementation speedup or regression.
[Saved frontier-shared medians](results/frontier-shared/summary.csv) ·
[Replay medians](results/frontier-shared-profile/summary.csv) ·
[Raw observations](results/frontier-shared-profile/observations.csv) ·
[Replay manifest](results/frontier-shared-profile/manifest.json)

## Native stack samples

The kernel denied access to `perf` events. GDB 17.1 interrupted the checker
on CPU 4 at pseudorandom requested intervals between 6 and 22 ms, with 320
stacks per case and at most 64 frames per stack. Each column counts stacks
with a matching frame anywhere on the stack. Columns overlap. The totals
include only stacks with `regionCheck`, `regionControlCheck`,
`checkPlan`, or `preparePlan` in a frame name. This rule also excludes some
checker frames whose callers were removed by tail calls. Debugger samples
are diagnostic and separate from the timings.

| Case | Checker stacks | Terminal compiler | SPP closure | SPP row join | Silent setup | Cached outer search | Grouped silent exploration |
|---|---:|---:|---:|---:|---:|---:|---:|
| `silent-chain-16` | 300 | 287 | 177 | 172 | 0 | 0 | 0 |
| `silent-chain-missing-16` | 295 | 281 | 179 | 171 | 0 | 0 | 0 |
| `upstream-cycle-delete-dup` | 306 | 0 | 0 | 27 | 69 | 237 | 150 |
| `upstream-small-dup-vs-same-output` | 279 | 0 | 0 | 18 | 77 | 185 | 34 |
| `guard-blocks-snapshot` | 283 | 0 | 0 | 15 | 112 | 140 | 48 |

The frame substrings for the six categories are `Full_compileBlock`,
`_SPP_close`, `_SPP_joinRow`, `Full_prepareSilentRelations`,
`Full_cachedSearch`, and `RegionSearch_exploreGrouped`, in column order.
[Raw stack samples](results/frontier-shared-profile/stacks.jsonl.gz)

The terminal compiler evaluates a sequence by compiling both operands
before composing them. For these chains, that means closing the entire
silent step relation before the ingress test selects packet value zero.
Separate breakpoint counts show how the row work scales. Each closure makes
one final square to detect the fixed point.

| Query | Squares called by `SPP.close` | `joinRow` calls within `SPP.close` |
|---|---:|---:|
| `silent-chain-4` | 3 | 12 |
| `silent-chain-8` | 4 | 32 |
| `silent-chain-16` | 5 | 80 |
| `silent-chain-missing-16` | 5 | 80 |

The chain is a candidate for computing exact ingress-restricted closure
while preserving the input-to-output relation. The region search offers a
separate candidate for inequivalent queries. In the cycle profile the
residual plan builder appeared on 208 of 306 stacks, with grouped silent
exploration on 150. The current checker completes reachable-region
exploration before comparing final-packet relations. Finding a certified
mismatch during exploration could avoid constructing later plans on some
negative cases. Both changes would need Lean correctness proofs and a
paired run across the complete workload. This profile changes no checker
code.
[Terminal compiler](../../packages/NetKATLean/NetKATLean/Full/TerminalSnapshot.lean) ·
[SPP closure](../../packages/NetKATLean/NetKATLean/Core/SPP.lean) ·
[Region search driver](../../packages/NetKATLean/NetKATLean/Full/Regions.lean) ·
[Breakpoint counts](results/frontier-shared-profile/closure-calls.csv)

## Reproduction

Run the timing replay and debugger runs sequentially from the repository
root. Use the saved adaptive executable with SHA-256
`4cd93c625f7fb5d8fc65b04e005d4099ef3f02b9c3940ac77aaecbd2e50204a0`.
The debugger runs use 6,000 trials for each chain, 12,000 for the cycle,
80,000 for the small output case, and 100,000 for the blocked snapshot.
All debug-run verdicts for the five sampled cases matched expectations.

```bash
python3 benchmarks/full/run.py /path/to/built/KATch profile-timings \
  --cpu 4 --regions --baseline-regions /path/to/saved/adaptive/netkat-full-bench

evidence=benchmarks/full/results/frontier-shared-profile
export DYNETKAT_PROFILE_INPUT="$PWD/profile-timings/inputs/silent-chain-16.postfix"
export DYNETKAT_PROFILE_COUNT=6000
export DYNETKAT_PROFILE_TRIALS=/tmp/silent-chain-16.trials.csv
export DYNETKAT_PROFILE_STACKS=/tmp/silent-chain-16.stacks.jsonl
taskset -c 0-3,5 gdb -q -nx -batch -x "$evidence/sample.gdb.py" \
  lean/.lake/build/bin/netkat-full-bench
taskset -c 0-3,5 gdb -q -nx -batch -x "$evidence/count-squares.gdb.py" \
  lean/.lake/build/bin/netkat-full-bench
```
