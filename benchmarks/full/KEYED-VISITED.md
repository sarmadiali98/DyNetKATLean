# One visited diagram per silent control

Silent frontier exploration now keeps one accumulated SPP diagram per
visited control. It looks up that diagram directly when subtracting
previously reached packets, then merges each fresh fragment into the
visited store. The visited store already has the shape required of the
returned closure. The search still expands only the fresh frontier.

Lean proves that insertion preserves unique control keys and that
merging fresh fragments decodes to set union. Under the uniqueness
invariant, lookup decodes to membership in the visited relation. The
generalized `RegionSearch.decode_exploreGroupedWith` theorem takes those
properties as hypotheses and proves that the explored store decodes to
the same finite frontier saturation. This preserves
`Full.silentRelations_correct` and `Full.regionCheck_eq_check`. The
finite-carrier bound is unchanged. A regression forces region search
through two snapshots and tests both inclusion and omission of a packet
that reaches a reused silent control in a later round.
[Frontier theorem](../../packages/NetKATLean/NetKATLean/Full/RegionSearch.lean) ·
[Store invariant and silent closure](../../packages/NetKATLean/NetKATLean/Full/Symbolic.lean) ·
[Regression](../../packages/NetKATLean/test_full_netkat.lean)

## Paired replay

The comparator hash matches the [shared-control-edges manifest](results/shared-control-edges/manifest.json).
The workload hashes, expected verdicts, Lean version, pinned KATch JAR,
and OpenJDK version match the baseline. One KATch JVM ran 150 warmups per
case. Five engines ran sequentially in rotating order on logical CPU 4,
with seven samples per engine and case and no deadline. All 700
verdicts matched. Checker times exclude parsing and process startup.

| Case | Shared edges (ms) | Keyed visited (ms) | Warmed KATch (ms) |
|---|---:|---:|---:|
| Cycle without `dup` | 0.517 | 0.491 | 0.106 |
| `e4` vs `e5` | 0.641 | 0.632 | 1.084 |
| `e4` vs `e6` | 0.857 | 0.847 | 0.993 |
| Test commutation after star | 1.151 | 1.154 | 2.942 |
| Upstream history reachability | 0.438 | 0.449 | 0.229 |

The new build had lower medians on 12 of 20 cases, with a median
candidate-to-baseline ratio of 98.5%. The cycle without `dup` took
5.0% less checker time. Star commutation was 0.2% slower, and the
upstream history reachability case was 2.6% slower. The largest relative
slowdown was 4.6% on the missing-snapshot 16-step chain, which uses the
separate terminal-snapshot path. Lean had lower medians than warmed
KATch on 11 of 20 cases. The cycle without `dup` still had the largest
absolute gap, 0.385 ms, and took 4.6 times the warmed KATch time.
[Case medians](results/keyed-visited/summary.csv) ·
[Raw observations](results/keyed-visited/observations.csv) ·
[Run manifest](results/keyed-visited/manifest.json)

A separate native-only repeat ran six batches of seven pairs on each of
the four profiled cases and balanced which build ran first. All 336
verdicts matched. Median paired times fell by 7.9% for the cycle without
`dup` and 4.5% for star commutation, where the new build was faster in
39 and 35 of 42 pairs, respectively. The median paired changes for the
two equivalent cycle cases were within 1.1% of baseline.
[Targeted medians](results/keyed-visited/targeted-summary.csv) ·
[Targeted observations](results/keyed-visited/targeted.csv)

```bash
(cd lean && lake build netkat-full-bench)
scratch=$(mktemp -d)
old=/path/to/shared-control-edges/netkat-full-bench
python3 benchmarks/full/run.py /path/to/built/KATch "$scratch/replay" \
  --cpu 4 --regions --baseline-regions "$old"
python3 -B benchmarks/full/results/keyed-visited/repeat-native.py \
  "$scratch" "$old" "$PWD/lean/.lake/build/bin/netkat-full-bench"
```
