# Full NetKAT symbolic checker optimization

## Profile

The baseline was the native Lean executable from the initial 20-case run.
I sampled the symbolic checker on `silent-chain-16` on logical CPU 4. The
kernel denied access to `perf` events, so GDB interrupted the running process
at pseudorandom intervals between 6 and 22 milliseconds and collected up to
35 frames per stack. The profile is diagnostic and is separate from the
timing run.

Of 160 stacks, three were in runtime initialization. Of the remaining 157:

| Frame present | Stacks |
|---|---:|
| Outer pair expansion | 108 |
| Silent SPP closure | 103 |
| Regrouping and union inside silent closure | 72 |
| Computing silent successors | 22 |
| Derivative labels | 14 |
| Encoding the concrete frontier | 12 |
| SPP compilation | 4 |
| Decoding the symbolic frontier | 2 |

Counts are inclusive and overlap. Residual-expression comparisons and
allocation or reference-count work were common at the top of the stacks.
The profile supports prioritizing the regrouping pass and repeated
expansion. The timings below measure the changes together.

## How KATch handles packet values

KATch starts with one work item containing two residual programs and
`SP.True`, the symbolic set of all input packets. For each residual it
memoizes `ε`, the input/output relation for runs that emit no snapshot, and
`δ`, a map from residual programs to SPP relations that describe which
snapshot can be emitted next. Overlapping transitions are split by SPP
intersection and difference, and the overlapping target becomes the union
of their residual programs.

The equivalence loop compares the two `ε` relations on the current input
set. For matching snapshot transitions it takes the forward image of the
intersection of the two relations, keeping only snapshots the two sides
can emit from the same input packet. For transitions available on only one
side it uses relation difference and pairs the leftover residual with zero.
The resulting symbolic packet set becomes the input of the next work item.
A map of already checked packet sets per residual pair lets the loop
subtract visited packets before expanding. This is how KATch avoids a
loop over concrete input and snapshot values. The upstream driver has an
internal 100,000-iteration guard. The harness adds no time limit.
[Upstream SPP transition construction](https://github.com/julesjacobs/KATch/blob/1af6d337bd45d3d95a32efd89b32fbdd76ee7efa/src/main/scala/Bisim.scala#L7-L73) · [Upstream equivalence search](https://github.com/julesjacobs/KATch/blob/1af6d337bd45d3d95a32efd89b32fbdd76ee7efa/src/main/scala/Bisim.scala#L352-L398)

## Verified changes

- **Incremental packet-set union.** Merge each successor diagram into its
  destination's existing diagram. Omit union work for identical diagrams or
  structural zero. Lean proves the merged store denotes exactly the same
  concrete successor set.
- **Compile each distinct silent instruction once per check.** The lookup
  returns a certified SPP for the requested instruction. The silent
  transition proof is generic over this compiler.
- **Follow actual snapshot labels.** Collect the configurations reachable by
  `dup` directly and group them by their emitted packet. A single empty
  successor pair represents all labels absent on both sides when such a
  label exists. Lean proves equality with the exhaustive successor set.
- **Expand only new residual-state pairs.** Mark newly reached pairs as the
  next frontier. Lean proves the result equals the original saturation at
  the same finite bound.

`Full.symbolicCheck_eq_check` proves equality of the final verdict with
`Full.check`. Full and dup-free regression tests continue to exercise the
proof boundaries. The implementation still enumerates initial packets and
materializes the actual snapshot values after silent closure. Carrying
symbolic packet regions through the outer equivalence search remains the
difference between this checker and KATch's approach.

In a second 157-stack sample after the changes, incremental merging appeared
on 61 stacks, silent successor computation on 48, and instruction compilation
on zero. Silent closure still appeared on 113 stacks. These are proportions
of samples from each version. The shorter optimized run means proportions
alone cannot be interpreted as changes in absolute time.

## Rerun

The same 20 input pairs were rerun on logical CPU 4 with OpenJDK 25.0.5.1.
KATch had 150 warmups per case in a single JVM, followed by seven timed
samples per case and engine. The harness imposed no deadline. All 420
timed verdicts matched the expected verdicts, and the manifest confirmed
the same input hashes as the baseline.

The optimized backend was faster than its baseline in all 20 cases. The
median of the old/new case-level ratios was **2.06×** (range **1.57–7.45×**).
It was still a median **2.23×** slower than the reference and **11.42×**
slower than warmed KATch by the same case-level calculation. The reference
had the lower median on every case and KATch had the lower median on
19 cases.

| Case | Old symbolic (ms) | Optimized symbolic (ms) | Reference (ms) | Warmed KATch (ms) |
|---|---:|---:|---:|---:|
| KATch e4 vs e5 | 28.309 | 13.044 | 2.413 | 0.471 |
| `dup*` vs 12-step approximation | 90.589 | 12.167 | 10.616 | 3.026 |
| Silent chain with 16 possible snapshots | 314.766 | 156.324 | 87.385 | 0.640 |
| Three-field snapshot branching | 135.830 | 49.526 | 46.064 | 3.550 |

[Baseline medians](results/summary.csv) · [Optimized medians](results/optimized/summary.csv) · [Optimized raw observations](results/optimized/observations.csv) · [Optimized run manifest](results/optimized/manifest.json)
