# Field skipping and default compression in NetKATLean

All **357 paired checks** completed with matching expected verdicts.
The optimized Lean implementation ran faster than its predecessor on
288 inputs and faster than warmed KATch on 130. The largest gain was on
Flip, where 99 of 100 cases improved. KATch still won 99 of those cases.

[Per-case results](results/spp-skip/pairs.csv) ·
[Family statistics](results/spp-skip/summary.csv) ·
[Raw records](results/spp-skip/observations.csv) ·
[Manifest](results/spp-skip/manifest.json)

## Timings

Times are median checker milliseconds across distinct inputs. The speedup
column is the geometric mean of the old Lean time divided by the new Lean
time for each matched pair. Values above one favor the new implementation.

| Family | Pairs | Previous Lean | New Lean | Warmed KATch | Speedup | Lean faster than KATch |
|---|---:|---:|---:|---:|---:|---:|
| Custom | 32 | 1.448 | 1.208 | 2.226 | 1.15× | 18 |
| Flip | 100 | 140.341 | 18.636 | 4.122 | 6.47× | 1 |
| Increment | 100 | 294.936 | 202.066 | 136.322 | 1.39× | 4 |
| Independent writes | 100 | 0.051 | 0.050 | 93.501 | 1.03× | 100 |
| Routed point queries | 25 | 13.127 | 10.815 | 3.594 | 1.13× | 7 |

![Flip and Increment checker time by size](results/spp-skip/scaling.svg)

**Flip at size 100** fell from 743.82 to 78.05 ms. KATch took 11.63 ms.
Increment at size 100 fell from 1,304.06 to 888.01 ms against 573.92 ms
for KATch. All eight grid cases favored Lean. On the 8 × 8 grid the
equal and unequal queries took 23.62 and 23.46 ms in Lean versus 130.43
and 119.61 ms in KATch.

**Tradeoffs.** Applying exception maps even at the terminal field raised
the custom median to 2.202 ms in the first sweep. Keeping terminal rows
directly lowered it to 1.208 ms on the rerun. Chain and topology cases
still show small regressions by geometric mean. The two Cogentco point
queries together account for 52.42 seconds of Lean's 92.92 seconds of
checker time. The suite totals were 136.20 seconds for previous Lean and
106.61 seconds for warmed KATch. A total over this mix of inputs is very
sensitive to those large cases and the independent-write shortcut.

## How the optimizations work

[Implementation](../../packages/NetKATLean/NetKATLean/Core/SPP.lean) ·
[Proofs](../../packages/NetKATLean/NetKATLean/Core/SPPTheory.lean) ·
[Regression tests](../../packages/NetKATLean/test_spp.lean)

**Field skipping.** A test or update on the third field of a four-field
packet now compiles to two skip markers, one active node and an identity
suffix. The skipped inputs must emerge unchanged. A pass marker covers any
number of trailing fields. When both operands preserve a field, union and
composition recur on the two continuations just once. Composition has a
unique admissible intermediate value for that field. When only one operand
skips, the ordinary row view restores the diagonal behavior. A skipped
prefix still costs one marker per field.

**Default rows.** A node may store a constant row or a diagonal rule plus
a map of exceptional inputs. A majority vote chooses a candidate after
normalizing diagonal rows. The builder checks every row and keeps the
compressed representation only when fewer than half the inputs differ.
A bad candidate can affect cost, never the verdict. Construction still
materializes the input table before compression. In the final implementation
the last field keeps its rows directly. Its children are Boolean leaves.
Identity reduction still applies at this level.

**Correctness.** The Lean proofs `unit_correct`, `liftField_correct` and
`skip_correct` establish the semantics of the unchanged suffix, a single
field and the two operations. `overrides_lookup` and `compact_correct`
establish that every row is retrieved exactly, for any candidate default.
`check_correct` and `check_iff_derives` connect the compiled result to
packet semantics and the derivation system. The axiom audit reports only
standard Lean axioms. Tests include 1,536 comparisons with finite tabulation,
mixed skipped and active fields, nested star, hash collisions, and constant
and identity defaults with an exceptional first input.

## Protocol

The [previous sweep](SPP.md) and this sweep use the same 357 postfix
inputs, expected verdicts, order, logical CPU 4, JVM training calls and
KATch assembly. Both engines receive the same inputs. A persistent JVM
receives 1,600 training calls before measurement. First position alternates
between Lean and KATch. Each measured query starts with fresh operation
caches. There is no CPU or wall-clock deadline. The Lean process has a
4 GiB address-space limit and the JVM a 4 GiB heap limit. Unrelated
baseline runs were active on other cores.

The 32 custom cases, 300 synthetic cases and 25 translated routed point
queries cover the shared dup-free workload. The independent-write
certificate remains enabled in both Lean sweeps. Native history-sensitive
NKPL workloads are outside this comparison. Times exclude parsing, startup
and I/O. Each case has one measured observation per engine. These separate
before/after sweeps do not isolate the two optimizations or estimate
run-to-run variance.

## Reproduction

Use the [pinned KATch build instructions](WARMED.md) and a fresh output
directory. Set K to the KATch checkout and CPU to a free logical processor.

```sh
D=benchmarks/dup-free
R=output/spp-skip-repeat
(cd lean && lake build NetKATLean netkat-spp-bench &&
  lake env lean ../packages/NetKATLean/test_spp.lean)
python3 "$D/spp.py" "$K" "$R" "$CPU"
python3 "$D/spp_skip_report.py" "$R" "$R/report"
```

The [first implementation in this study](results/spp-skip-first/SPP.lean.txt)
and [its full sweep](results/spp-skip-first/pairs.csv) preserve the version
that also compressed terminal rows. The final suite ran from scratch after
changing that representation choice.

The [previous compiler source](results/spp/SPP.lean.txt) matches its
recorded hash. The report script also works on the archived CSV and
manifest without regenerating the inputs.
