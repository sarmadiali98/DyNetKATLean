# Field decision diagrams for dup-free NetKAT

[Implementation](../../packages/NetKATLean/NetKATLean/Core/FieldDD.lean) ·
[Tests](../../lean/test_symbolic_netkat_differential.lean) ·
[Raw nanoseconds](results/field-dd.csv)

## What the checker does

`FieldDD.check` compares two policies on a schema with `d` fields and `n`
values per field. For each input packet, equality means both policies produce
the same set of output packets. Output ordering is immaterial.

### Independent writes before diagram construction

The following optimization postdates the original field-DD measurements.
For sequences of single-field writes and unions of writes to the same field,
`Factored.compileBlock` records one nonempty choice list per written field.
Missing fields preserve their input. Composition keeps the last write to
each field. This works because the second block cannot inspect earlier
values, and a nonempty earlier write always provides an intermediate
value. `compose_iff` constructs that intermediate packet. `compile_ok`
proves the representation agrees with packet semantics. `certified_sound`
only certifies equality. Different list orders, unsupported policies and
correlated alternatives go through the complete checker below.

For KATch Figure 11, `nondet-11` asks whether executing the same block twice
equals executing it once. The block independently assigns sw, pt and dst
values 0 through 11. Three lists of 12 entries describe 1,728 outputs per
input. The old checker crossed the 256-input threshold at nondet-6 and
used symbolic bit relations. Its composition renames variables and fuses the join
with projection of intermediate variables. The 2,985,984 possible pairs
describe the semantics, not an observed allocation count. KATch c47e741
uses TestMut field nodes with shared continuations and memoized SPP.seq
(src/main/scala/SPP.scala, lines 878–912). The Lean shortcut exploits
independence directly and does not implement arbitrary SPP composition.

[Diagnostic run](results/nondet-factored.csv) uses one fresh Lean process
per saved postfix input under a 4 GiB address-space limit and the stored
warmed KATch results. All 100 verdicts agreed. Timings separate parsing
and checking and exclude process startup. These single samples were taken
at different times with other jobs active. Use them for regression
diagnosis only. The previous nondet-11 run failed after 745.73 seconds
of wall time, so there is no completed baseline checker time for a ratio.

### Complete fallback

For up to 256 input packets the checker builds multi-terminal decision diagrams.
Each level reads one whole input field. Its numeric value selects a branch in a
linked table. A leaf stores the possible output packets. A union combines
output sets and composition follows the second diagram for every intermediate
packet. For `p · q*`, the checker starts the closure only at outputs of `p`.
Star starts with the initial packet and adds newly reached packets until
stable. The maximum iteration count is the number of packets. The existing
finite reachability theorem proves that this includes every reachable output.

This representation tabulates all inputs, even when subtrees subsequently
share storage. The 256-packet threshold is an engineering choice to limit
that cost. Above it the checker uses the existing symbolic implementation.
Both branches have identical semantics. The generic heterogeneous-schema API
is unchanged. All 32 cases here fit within the threshold.

## What Lean proves

* `walk_tab` proves that following the branches for an input returns the
  specified output list.
* `intern_correct` and `intern_present` prove that a node returned from
  hash-consing equals the requested node and is present in the resulting
  table. Branches cache their structural hash. A hash match still requires
  key equality. No proof assumes pointer identity or collision freedom.
* `cached_correct` and `cached_repeat` cover union, composition, star and
  composition with star. A dependent table entry certifies the result for
  its operation and operands. Immediately repeating the operation hits
  the cache. Both policies share the same per-query arena.
* `close_correct` and `starRow_correct` relate iteration to finite
  reachability and then to unbounded star. `compile_correct` relates
  membership at each leaf to the original relational semantics.
* `equiv_correct` proves the Boolean answer is true exactly for semantic
  equality. `check_eq` proves agreement with the existing Lean checker.

Structural interning can share equal suffixes, leaves and subtrees. Distinct
lists containing the same outputs in different orders can occupy different
nodes. The final comparison uses mutual inclusion, so this affects sharing
opportunities only.

## Experiment

One fresh process per engine and case, one API call, CPU 2 on an Intel
Core i5-8500. The timer covers the checker after parsing. These are diagnostic
cold timings. JVM class loading and JIT compilation can affect the first
KATch invocation. This run does not establish warmed throughput or statistical
significance. Timings include all changes together and cannot identify
individual speedups from each optimization.

The baseline is the preceding [verified symbolic checker](OPTIMIZATIONS.md)
on its 18 previously timed cases. Empty baseline cells denote unmeasured
cases. The candidate and KATch run on every case. The runner checks each
input SHA-256 against the recorded finite-oracle corpus and rejects any
verdict mismatch.

All 32 verdicts agreed with KATch and the finite oracle. The median of the
18 per-case speedup ratios over the prior checker was 8.33×. The following
rows cover equivalent pairs. Both verdicts are included in the CSV.

| Query | Prior Lean (ms) | Field DD (ms) | KATch (ms) | Lean speedup |
|---|---:|---:|---:|---:|
| chain-8 | 2.995 | 0.283 | 202.058 | 10.58× |
| chain-16 | 36.139 | 1.152 | 226.664 | 31.38× |
| chain-32 | n/a | 5.076 | 291.072 | n/a |
| chain-64 | n/a | 27.669 | 482.051 | n/a |
| chain-128 | n/a | 171.151 | 947.277 | n/a |
| grid-3 | 4.195 | 1.010 | 210.788 | 4.15× |
| grid-4 | 32.130 | 3.815 | 263.188 | 8.42× |
| grid-6 | 703.512 | 27.744 | 481.848 | 25.36× |
| grid-8 | 7606.071 | 124.650 | 750.350 | 61.02× |
| pipeline-1 | 0.107 | 0.091 | 158.684 | 1.18× |
| pipeline-2 | 2.454 | 0.534 | 170.306 | 4.59× |
| pipeline-3 | 32.154 | 4.617 | 166.325 | 6.96× |
| pipeline-4 | n/a | 41.849 | 174.751 | n/a |
| topology-Mren | n/a | 0.323 | 196.739 | n/a |
| topology-Belnet2003 | n/a | 8.842 | 279.466 | n/a |
| topology-Cogentco | n/a | 2613.054 | 4281.728 | n/a |

## Reproduction

Use the pinned assembly and generated input directory from the
[benchmark instructions](README.md). For the baseline save the previous
`netkat-dup-free-bench` binary. It uses `netkatNativeEquivFinite p q` at the
verdict line of [the same runner](../../lean/DyNetKAT/BenchmarkDupFree.lean).
The candidate uses `FieldDD.check`. Run from the repository root on Linux
with the environment variables pointing to those files and directory.

```sh
(cd lean && lake build netkat-dup-free-bench)
(cd lean && lake env lean test_symbolic_netkat_differential.lean)
taskset -c 2 python3 benchmarks/dup-free/compare_builds.py \
  "$INPUTS" "$BASELINE" "$JAR" --all-cases \
  --groups chain-8 chain-16 grid-3 grid-4 grid-6 grid-8 pipeline-1 pipeline-2 pipeline-3 \
  > field-dd-repeat.csv
```

Lean 4.19.0 and OpenJDK 25.0.5.1 were used. SHA-256 digests of the binaries
used in this run follow.

| Artifact | SHA-256 |
|---|---|
| Prior Lean | `1a86690c0dde7799af7cf61ace9d5e62704cdc183bfe12c92f6430de8d1b3b40` |
| Field DD | `20048636795012d34d4709e6cafefb7ca71aa23a178c325b85a6570f50d84739` |
| KATch c47e741 | `fc9aebce569257bbb0b637cfcb1438ce94c38414f2174a183ffb49aae5f8469f` |
