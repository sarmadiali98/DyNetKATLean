# Verified dup-free checker optimizations

> Historical phase report. See the [current optimization inventory](OPTIMIZATION-INVENTORY.md) and [frozen comparison](FROZEN.md) for the current backend.
This records the first optimization phase. The [next phase](FIELD_DD.md)
adds a separate field diagram backend and new measurements.

The public query still compares two policies over one finite packet schema.
The compiler uses the equality theorem `netkatNativeEquiv_shared` to select
the optimized implementation. The argument is universal over layouts and
policies. Its proof does not depend on the benchmark or a size bound.

## What transfers from KATch

The reference is [KATch c47e741](https://github.com/cornell-netlab/KATch/tree/c47e7419c5b78f48361faeeaadfbe56b430eb224).
The benchmark calls [Bisim.bisim](https://github.com/cornell-netlab/KATch/blob/c47e7419c5b78f48361faeeaadfbe56b430eb224/src/main/scala/Bisim.scala#L352).
Without dup, the derivative map is empty and the relevant computation is
the [memoized packet transformer](https://github.com/cornell-netlab/KATch/blob/c47e7419c5b78f48361faeeaadfbe56b430eb224/src/main/scala/Bisim.scala#L163).
The comparison uses neither a depth bound nor packet sampling.

| KATch technique | NetKATLean implementation and proof |
|---|---|
| Cache expression results and share substructures | Share identity and cache only referenced updates across both policies. Each field shares one frame describing input validity and preservation of other fields. See `memo_eq`, `assign_factor` and `sharedCompile_eq`. |
| Compose compatible branches directly | `Guard.product_correct` proves that fusing conjunction with existential elimination gives the exact original diagram. Equal branches under an erased bit are merged once. |
| Restrict the packet set before continuing | `compile_test_seq` turns a leading test into a Boolean conjunction over the input bank. |
| Repeated squaring for unrestricted star | Both systems already used this strategy. Lean retains its original fixed point for standalone star. |
| Propagate only relevant packets | A separate Lean specialization for a syntactic test followed by star uses the fixed point below. KATch's [SPP.star](https://github.com/cornell-netlab/KATch/blob/c47e7419c5b78f48361faeeaadfbe56b430eb224/src/main/scala/SPP.scala#L1056) itself uses squaring. |

KATch also [interns field-level nodes](https://github.com/cornell-netlab/KATch/blob/c47e7419c5b78f48361faeeaadfbe56b430eb224/src/main/scala/SPP.scala#L385)
and [memoizes composition](https://github.com/cornell-netlab/KATch/blob/c47e7419c5b78f48361faeeaadfbe56b430eb224/src/main/scala/SPP.scala#L878).
The Lean cache currently covers writes and their shared components. General
node interning and pairwise operation caches remain open. A verified design
would need to relate node identifiers to canonical diagrams, validate cache
hits and ensure that sharing survives compilation. The current proof uses
structural equality. It makes no assumption about pointer identity.

## Why restricted star is exact

For input relation R and transition H, begin at G = R and replace G by
G + G·H until unchanged. The right bank of H is renamed just once.
Every iteration retains every old pair. Each strict change removes at least
one rejected Boolean valuation, so the finite rank decreases. Every iterate
is contained in R·H*. At stability G contains R and G·H ≤ G, so right
star induction gives R·H* ≤ G. Together these inclusions give equality.

See [Closure.lean](../../packages/NetKATLean/NetKATLean/PacketAdapter/Closure.lean)
for `rank_union_lt` and `reach_correct`, and
[Core/Symbolic.lean](../../packages/NetKATLean/NetKATLean/Core/Symbolic.lean)
for `compile_reach`. This can require more rounds than squaring on long
paths. A broad input predicate may provide little pruning.

## Preliminary measurements

[Raw checker times](results/verified-optimizations.csv) are nanoseconds.
Each engine ran once per input in a fresh process. Parsing and process launch
are outside the timer. JVM warmup can dominate small cases. Runs were
collected in separate passes without CPU isolation. Treat these as diagnostic
measurements, not publication estimates. All 18 candidate and KATch verdicts
matched the finite oracle, with both equivalent and inequivalent policies.

| Equivalent query | Original Lean | Optimized Lean | KATch | Lean speedup |
|---|---:|---:|---:|---:|
| 4×4 | 1.035 s | 0.0326 s | 0.127 s | 31.7× |
| 6×6 | 50.46 s | 0.705 s | 0.207 s | 71.6× |
| 8×8 | historical 835.40 s | 7.84 s | 0.383 s | historical 106.5× |

The first two baselines used the pre-change executable at cbfeb13.
The [archived 8×8 run](results/no-deadline-grids/raw.csv) was collected
separately. Its baseline cells are left empty in the new CSV. On each grid,
one location field encodes vertices, each directed edge tests the source
and writes the destination, and star permits any finite number of hops.
From one source the query compares the resulting relation with an explicit
union of reachable destinations. The negative variant omits one destination.

## Reproduction

Save the benchmark executable built at cbfeb13 before rebuilding the candidate.
Use the inputs and pinned KATch assembly from the [benchmark instructions](README.md).
From the repository root run

```sh
(cd lean && lake build netkat-dup-free-bench)
(cd lean && lake env lean test_symbolic_netkat_differential.lean)
python3 benchmarks/dup-free/compare_builds.py "$INPUTS" "$BASELINE" "$JAR" > comparison.csv
```

The script checks input hashes and verdicts against the recorded corpus.
The default includes 16 cases. Use `--groups grid-8` for a fresh three-way
comparison on the two largest grids, allowing time for both baseline runs.
Use the original blocked experiment for warmed measurements and repeated trials.
