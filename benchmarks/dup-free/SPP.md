# Verified symbolic packet programs in NetKATLean

> This report describes the [previous implementation](results/spp/SPP.lean.txt). See [the follow-up](SPP-SKIP.md) for field skipping and default compression.

**All 357 paired checks finished and agreed with their expected verdicts.**
The general SPP backend now handles cases that exhausted memory in the older
checker. The large speedup on independent writes comes mainly from the
separate, verified write certificate. KATch still leads on most Flip,
Increment and routed point queries.

[Paired measurements](results/spp/pairs.csv) · [Family summary](results/spp/summary.csv) ·
[All timing records](results/spp/observations.csv) · [Unfactored run](results/spp/unfactored.csv) ·
[Inputs, environment and hashes](results/spp/manifest.json)

## What the timings show

Each row summarizes distinct queries. Times are medians across the cases in
that family, in milliseconds. The ratio is the geometric mean of **paired**
KATch time divided by Lean time. Above one favors Lean. These are single
observations per case and engine, so the table measures this sweep and
cannot quantify run-to-run uncertainty.

| Workload | Cases | Lean faster | Lean median | KATch median | Ratio |
|---|---:|---:|---:|---:|---:|
| Custom | 32 | 13 | 1.448 | 1.445 | 1.25 |
| Flip | 100 | 1 | 140.341 | 3.942 | 0.038 |
| Increment | 100 | 2 | 294.936 | 127.820 | 0.421 |
| Nondeterministic writes | 100 | 100 | 0.051 | 97.042 | 1074.03 |
| Routed point queries | 25 | 5 | 13.127 | 4.194 | 0.653 |
| Same nondeterministic writes with the certificate disabled | 100 | 14 | 117.662 | 97.042 | 0.711 |

The last row reuses the original KATch measurements. It does not add 100
new benchmark inputs. The custom ratio reflects a few large wins. On the
8 × 8 grid, the equal pair took 26.02 ms in Lean versus 186.85 ms in KATch.
The unequal pair took 25.70 ms versus 133.85 ms. The two Cogentco routing
queries took 30.96 and 30.34 seconds in Lean versus 25.24 and 25.85 in KATch.

![Checker times by input size](results/spp/synthetic.svg)

### Where the improvement on nondet-11 comes from

The query asks whether assigning any of twelve values independently to each
of three fields twice gives the same relation as doing so once. The old Lean
run failed under a 4 GiB address-space limit after 745.73 seconds of wall time.
It provides no completed checker time for a baseline speedup.

| Checker | Checker time (ms) |
|---|---:|
| SPP with independent-write certificate | 0.017728 |
| General SPP alone | 3.207431 |
| Warmed KATch | 0.982222 |

General SPP alone solves the memory problem here. It still takes about 3.27
times KATch's checker time on this input. The independent-write proof gives
a further shortcut. At size 100 the respective times were 0.095, 799.117 and
706.736 ms. Neither shortcut timing predicts performance on correlated
assignments. A useful next target is Flip, where the checker processes
unchanged fields even when the policy mentions only one of them.

## What runs and what Lean proves

[Core implementation](../../packages/NetKATLean/NetKATLean/Core/SPP.lean) ·
[Public theorems](../../packages/NetKATLean/NetKATLean/Core/SPPTheory.lean) ·
[Tests](../../packages/NetKATLean/test_spp.lean)

The public entry point is `DyNetKAT.NetKAT.SPP.check` for dup-free policies
over `Fin d → Fin n`. It first tries the independent-write certificate from
[FieldDD](FIELD_DD.md). If this cannot prove equality, `SPP.compareDD`
compiles both policies in a shared arena. There is no packet-count cutoff
on that path. The existing heterogeneous-schema API and the older benchmark
executable remain available.

* A field node reads an input value. Its sparse row maps possible output
  values to continuations for the remaining fields. Missing outputs reject.
  Different choices can lead to different continuations, preserving
  correlations. A terminal Boolean accepts or rejects the empty suffix.
* The builder removes duplicate candidate keys, sorts the outputs and
  omits zero continuations. Uniform rows share a default. A diagonal row
  with a common continuation is stored as an identity branch. Structural
  interning checks actual keys on hash collisions. Equality has an exact
  semantic fallback, so correctness does not require pointer identity or
  a global uniqueness assumption.
* Union combines matching continuations. Composition takes the union of
  products over possible intermediate field values. A dependent cache
  stores the operation, depth and both operands with an erased proof of
  the result. The implementation memoizes recursive union and composition.
  Star reuses those operations. It has no separate star-result table.
* Standalone star starts from identity union the body and squares until
  stable. Reflexivity preserves shorter paths. Every round covers at least
  one more path length. Finite reachability proves the packet cardinality
  is a sufficient bound, even if equality does not stop the iteration early.
  For a prefix followed by star on one or two fields, propagation starts
  at the prefix and repeatedly adds the current relation composed with
  the body. The threshold affects performance only.
* `SPP.check_correct` states equality of packet relations exactly when
  the checker returns true. `check_eq` connects it to the prior verified
  checker and `check_iff_derives` connects it to the NetKAT derivation
  system. The proofs concern Lean semantics. The external workload
  translators, parsers, clocks and JVM are outside that theorem.

This is a finite field-based SPP implementation. It uses explicit field
levels, sparse output rows and compressed uniform cases. KATch can also
skip levels and represent default behavior alongside exceptional inputs.
The algorithms need not create the same internal graphs.

## Measurement protocol and scope

The 32 custom pairs use an independently checked finite packet oracle.
The 300 synthetic pairs come from the pinned KATch artifact's fig11
directories at sizes 1 through 100. The 25 point queries are the shared
dup-free translations of fig10 reachability and unreachability checks.
They eliminate unobserved ports and histories. Both engines receive the
same postfix inputs. The original history-sensitive, slicing and other
native-only NKPL checks are outside this comparison. See [scope and
translation details](WARMED.md).

The run used Lean 4.19.0, OpenJDK 25.0.5.1 and an Intel i5-8500. Engines
alternated first position in a shuffled sequence on logical CPU 4. Other
baseline jobs were active on other cores. A single JVM received 1,600
training calls before timing. The upstream harness clears caches before
each pair. Lean starts a fresh process and creates a fresh arena per
comparison. Neither engine has a CPU or wall-time deadline. Lean's 4 GiB
address-space limit differs from the JVM's 4 GiB heap limit. This is not
a memory comparison. The checker columns exclude startup, file I/O and
parsing. The training records repeat batch wall time on each row.

## Reproduce on Linux

Use the pinned checkout and assembly containing `nkpl.KatchBenchmark`
from [the setup instructions](WARMED.md). Set K to that checkout and CPU
to a free logical CPU. Use a new output directory. The ablation runs after
the paired experiment on the same core.

```sh
D=benchmarks/dup-free
R=output/spp-repeat
(cd lean && lake build NetKATLean netkat-spp-bench netkat-spp-only &&
  lake env lean ../packages/NetKATLean/test_spp.lean)
python3 "$D/spp.py" "$K" "$R" "$CPU"
python3 "$D/spp_ablation.py" "$R"
python3 "$D/spp_report.py" "$R" "$R/report"
```
