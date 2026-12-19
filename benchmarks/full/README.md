# Full NetKAT history benchmark

[Keyed visited store](KEYED-VISITED.md) · [Silent frontier profile](SHARED-EDGES-FRONTIER-PROFILE.md) · [Shared control edges](SHARED-CONTROL-EDGES.md) · [Early mismatch follow-up profile](EARLY-MISMATCH-PROFILE.md) · [Early mismatch detection](EARLY-MISMATCH.md) · [Guarded ingress closure](GUARDED-INGRESS.md) · [Silent-chain profile and baseline replay](SILENT-CHAIN-PROFILE.md) · [Frontier setup](FRONTIER-SETUP.md) · [Adaptive closure](ADAPTIVE-CLOSURE.md) · [Silent squaring](SILENT-SQUARING.md) · [Frontier checker profile](REGION-PROFILE.md) · [Symbolic outer search](REGIONS.md) · [Earlier optimizations](OPTIMIZATIONS.md)

The suite measures equivalence of packet histories with `Full.check`,
`Full.symbolicCheck`, `Full.regionCheck`, and KATch's `Bisim.bisim`.
The [latest paired run](KEYED-VISITED.md) also measures the preceding
`Full.regionCheck` build. The hybrid symbolic
checker keeps an SPP per residual control during silent closure. It composes
each set with the verified SPP for a test or assignment, then unions the
result into the destination control's set. The shared automaton search reads
the closed frontier as concrete configurations to handle `dup` transitions
and final packets. It still enumerates finite input packets and concrete
snapshot labels. The finite saturation bounds count automaton states and
have no history-depth cutoff.

## Workload provenance

The suite has 20 equivalence queries. Six use only operands from the KATch
checkout. One compares an upstream program with a generated variant. The
other 13 are generated locally.

| Source | Queries |
|---|---|
| [KATch cycle examples e4, e5, e6](https://github.com/julesjacobs/KATch/tree/1af6d337bd45d3d95a32efd89b32fbdd76ee7efa/nkpl/misc/examples/nk) | Compare `e4` with `e5` and `e6`. Compare `e4` with a variant that removes its `dup`. |
| [KATch small tests](https://github.com/julesjacobs/KATch/blob/1af6d337bd45d3d95a32efd89b32fbdd76ee7efa/nkpl/tests/small.nkpl) | Reuse assertions at lines 18, 21 and 108. They exercise test/dup commutation after star, nonemptiness of a history, and the difference between writing a value with and without recording it. |
| [KATch history reachability tests](https://github.com/julesjacobs/KATch/blob/1af6d337bd45d3d95a32efd89b32fbdd76ee7efa/nkpl/tests/test.nkpl#L1) | Reuse the first assertion, which asks whether a two-hop walk with one snapshot per hop can reach the destination. |
| [Generated cases](run.py) | Snapshot placement and order, guard-blocked duplication, unbounded `dup*` against its unfolding and a 12-step approximation, silent chains with 4, 8 and 16 possible snapshots, and factored versus expanded snapshot choices over two or three fields. |

Upstream operands are transcribed to the same postfix input used by both
adapters. The harness prefixes both operands with the same explicit
domain guard. For each of the `d` fields it allows values in `0..n-1`.
All writes use values in that domain. Thus every emitted snapshot and final
packet is in the same finite space for Lean and KATch, and KATch drops inputs
outside it on both sides. KATch's larger paper workloads include history
operations such as `forward` and field projection in NKPL. This run covers
the direct full-NetKAT equivalence interface on the cases above.

## Reproduction

On Linux with `taskset`, Python 3.11+, Lean 4.19.0, sbt and a JDK:

```bash
git clone https://github.com/julesjacobs/KATch.git /tmp/katch-full
git -C /tmp/katch-full checkout 1af6d337bd45d3d95a32efd89b32fbdd76ee7efa
(cd /tmp/katch-full && sbt assembly)
(cd lean && lake build netkat-full-bench)
python3 benchmarks/full/run.py /tmp/katch-full output/full-history --cpu 4 --regions
```

Choose an available logical CPU for `--cpu`. Each engine runs sequentially
on that CPU, rotating engine order per sample. No deadline is imposed. One
JVM runs 150 untimed checks per case before any timed samples. KATch clears
its algorithm caches before parsing each trial, preserving JVM JIT warmup.
Each native Lean engine starts a fresh process per trial. The checker time
excludes parser and process startup time. Seven measured samples per case
and engine are the default, and every verdict is checked. The runner retains
each timing, median, input, and the hashes and environment used for the run.

## Initial results from December 17, 2026

The run used OpenJDK 25.0.5.1 on logical CPU 4. All three engines returned
the expected verdict in all 420 timed checks. On these cases the symbolic
checker took a median of **4.57×** the reference time across case-level
ratios (range **2.91–8.86×**) and **38.56×** warmed KATch time (range
**4.64–483.81×**). KATch had the lowest median on every case.

| Case | Reference (ms) | Symbolic (ms) | KATch (ms) |
|---|---:|---:|---:|
| Upstream e4 vs e5 | 5.502 | 28.309 | 0.641 |
| Upstream test commutation after star | 2.999 | 12.847 | 2.166 |
| Upstream two-hop history reachability | 1.429 | 7.384 | 0.217 |
| `dup*` vs 12-step approximation | 10.228 | 90.589 | 2.151 |
| Silent chain with 8 possible snapshots | 10.508 | 47.484 | 0.287 |
| Silent chain with 16 possible snapshots | 83.393 | 314.766 | 0.651 |
| Factored vs expanded snapshots over three fields | 46.651 | 135.830 | 0.649 |

These timings are from the initial three-engine run. That symbolic
checker builds SPPs from concrete boundary states, compiles
silent instructions during closure, and shares the reference checker's
explicit outer equivalence search. The timings measure the complete
checker and do not attribute the gap to individual operations.

[All medians](results/summary.csv) · [Raw observations](results/observations.csv) · [Run manifest](results/manifest.json)
