# Dup-free NetKAT equivalence

> [Field skipping and default compression](SPP-SKIP.md) covers the latest
> 357 paired checks with a warmed JVM, including the cost of terminal compression.
> [The earlier SPP sweep](SPP.md) includes the independent-write ablation.

> [Warmed comparison, published queries and raw evidence](WARMED.md)
> covers all 32 custom pairs without the historical warmup cutoff.

This experiment compares the standalone NetKATLean and KATch equivalence
entry points. NetKATLean now uses `FieldDD.check` over
`Fin fields → Fin values`. It dispatches to the field diagram backend for
at most 256 possible input packets and to `netkatNativeEquivFinite` otherwise.
See [field diagram results and proofs](FIELD_DD.md) for the new single-run
comparison. The archived blocked results used the earlier checker. KATch uses the upstream `Bisim.bisim` entry point
from the [PLDI 2024 system](https://doi.org/10.1145/3656454).
The [artifact source](https://github.com/cornell-netlab/KATch/tree/c47e7419c5b78f48361faeeaadfbe56b430eb224)
is pinned at `c47e7419c5b78f48361faeeaadfbe56b430eb224`, the upstream default
branch revision resolved for this experiment. The Scala benchmark entry point
calls the upstream API through a separate main class.

## Workloads and validation

The 32 cases are equivalent and inequivalent pairs at 16 configurations.

| Family | Configurations | Query |
|---|---|---|
| Directed chain | 8, 16, 32, 64, 128 nodes | Can a packet reach the last node from the first? Compare with a direct input/output rule or zero. |
| Bidirectional grid | 3×3, 4×4, 6×6, 8×8 | Compare the reachable output set from one ingress with an explicit set or the same set missing one output. |
| Independent writes | 1–4 fields, four values per field | Compare guarded independent updates with reversed stages or with one stage omitted. |
| Topology Zoo | Mren, Belnet2003, Cogentco | Apply the same reachable-output query to undirected adjacency data from the pinned KATch checkout. |

Each file serializes two ASTs in postfix notation. Both engines consume the
same bytes, including a guard on each input field restricting it to the
declared domain. Tests and complements leave packets unchanged, assignments
write only declared values, and every composite preserves the domain on an
admitted input. Thus executions in KATch never leave the finite packet domain.
Packets outside that domain are rejected by both KATch operands. The
constructors used are zero, identity, field equality and its complement,
field assignment, union, sequence, and star. The Topology Zoo cases use links
as a transport relation and do not reproduce the published KATch routing
queries.

An independent Python oracle enumerates concrete packets and evaluates
policies as relations with bitset rows. Its star implementation uses
Warshall closure. The generator checks the declared answers before launching
either engine. An inequivalent row in the manifest includes a distinguishing
pair of packet indices in lexicographic enumeration order. The first pass
checks completed verdicts against the oracle. Every later completed
invocation repeats this check. An incorrect answer or operational error
fails the campaign. A timeout is right-censored at the process deadline.

## Timing protocol

- Both tools run serially on the same logical CPU. Fresh process blocks
  shuffle cases with a recorded seed and alternate which engine runs first
  for each case. The measurement is five fresh processes per case and engine
  with a five-second process deadline. Report separately the API duration
  within a fresh process and parent-measured wall time through process exit.
  Wall time includes input loading, parsing, startup, output, and shutdown.
- The in-process experiment includes cases whose first-pass API check
  finishes in at most 300 ms in both tools. It launches five independent
  processes per engine and case, discards 64 warmup iterations in each
  process, and takes the median of 21 subsequent API durations. The entire
  process has a 30-second deadline. KATch calls upstream `clearCaches()`
  before each parse. Its AST construction and hash-consing during parsing
  occur outside the API timer. Upstream AST interning tables can survive
  the cache reset. Both engines rebuild the input AST at every
  iteration. The Lean API includes diagram construction and initializes fresh
  tables on each call. This regime keeps runtime/JIT state across iterations.
- The API timer starts after construction of the two policy ASTs and ends
  at the Boolean result. It includes symbolic compilation and closure.
  Parsing and API time are retained in separate raw columns. KATch uses
  its normal Boolean equivalence mode. No witness is constructed or timed
  by either adapter.
- A summary median is the median of process-level measurements. A ratio is
  the median of paired KATch/Lean ratios within a case, with min/max across
  those pairs. Ratios above one favor Lean. Ratios use only blocks completed
  by both engines. Report completion alongside latency, and avoid pooling
  censored and completed cases into a single speedup. The five blocks
  quantify variation on this host across processes.

## Scope of the result

The five-second deadline represents an interactive single-query budget.
The warm subset is selected by the stated gate rule, so its results describe
that easier subset. The graph policies emphasize packet reachability and
explicit finite closure. The pipeline policies emphasize composition over
multiple fields. The comparison covers these finite schemas, two concrete
implementations, and one host. The two engines also differ in runtime,
representation and caching. A mechanism claim about where the time goes
requires profiling.

As a guard-sensitivity check, the reproduction can repeat one fresh-process
block on all 24 graph cases with the extra guard removed on both sides.
Every graph operand already restricts the initial value to a single ingress
or is zero. With one field in each of these cases, removing the extra guard
therefore preserves restricted equivalence even over KATch's integer domain.
The pipeline cases retain their original guards and are outside this
sensitivity check.

## Reproduce

Build with the repo's pinned Lean toolchain and the pinned upstream JVM tool
checkout. The KATch adapter is compiled as an additional source without
changing the upstream implementation.

```sh
(cd lean && lake build netkat-dup-free-bench)
repo="$(pwd)"
git clone https://github.com/cornell-netlab/KATch /tmp/netkat-bench-katch
git -C /tmp/netkat-bench-katch checkout --detach c47e7419c5b78f48361faeeaadfbe56b430eb224
(cd /tmp/netkat-bench-katch && sbt -batch \
  "set Compile / unmanagedSources += file(\"$repo/benchmarks/dup-free/KatchBenchmark.scala\")" \
  assembly)
python3 benchmarks/dup-free/run.py /tmp/netkat-bench-results \
  --katch-source /tmp/netkat-bench-katch \
  --jar /tmp/netkat-bench-katch/target/scala-3.3.1/KATch-assembly-0.1.0-SNAPSHOT.jar \
  --cpu 2
python3 benchmarks/dup-free/plot.py /tmp/netkat-bench-results/summary.csv \
  /tmp/netkat-bench-results/fresh-process.svg
python3 benchmarks/dup-free/plot.py /tmp/netkat-bench-results/summary.csv \
  /tmp/netkat-bench-results/warmed-api.svg --warm
python3 benchmarks/dup-free/audit.py /tmp/netkat-bench-results
python3 benchmarks/dup-free/guard_sensitivity.py /tmp/netkat-bench-results \
  /tmp/netkat-bench-guard-sensitivity
```

Use an available CPU on the reproduction host. The plot script requires
Matplotlib. The harness records executable, source, and input hashes,
toolchain versions, command lines, configuration, raw observations and
per-process logs. Timeouts are recorded even if no verdict was emitted.

To rerun without process deadlines, add `--no-deadline` to the campaign
command and choose a fresh output directory. The manifest records both
deadlines as null. The guard sensitivity command inherits the campaign's
fresh-process deadline setting. The 300 ms criterion still determines
which cases are eligible for warmed measurements. It does not stop a
process after 300 ms.

To audit the archived primary run without rebuilding either tool:

```sh
mkdir -p /tmp/netkat-bench-evidence
tar -xzf benchmarks/dup-free/results/evidence.tar.gz -C /tmp/netkat-bench-evidence
python3 benchmarks/dup-free/audit.py /tmp/netkat-bench-evidence/campaign
```

See [measured results](RESULTS.md) for the performance and completion claims.

## Guarded routed point queries

`guarded_routes.py` generates 27 two-field, dup-free policies. A packet has
a switch and a class. The policy can write the switch and only tests the
class. Each topology has an open route and two variants with a single guard
changed from class 0 to class 1. The ingress rule admits class 0. Changing a
later rule blocks every packet admitted by ingress, even though the target
has an incoming rule and the switch graph still has a path to it.

The generator crosses three path lengths (8, 24 and 64 hops) with three
topologies (chain, additional fan-out and additional fan-in). A concrete
graph traversal independently checks the projected path and the reachability
verdict for both classes before serialization.

```sh
(cd lean && lake build NetKATLean netkat-spp-bench)
python3 benchmarks/dup-free/spp.py /path/to/KATch output/guarded-run 4 \
  --suite guarded-routes --rounds 3 --compare-forward --compare-backward
python3 benchmarks/dup-free/spp_repeated_report.py output/guarded-run
```

Use a built KATch checkout at the pinned revision and pick an available
logical CPU. Each measurement uses the pinned core, a warmed persistent
JVM for KATch, and no time deadline. The existing 357-case suite remains
available as the default. Use `--suite all` to include both sets.

## Paper artifact baseline

Use the [frozen 384-case comparison](FROZEN.md) for the paper artifact.
It pins the inputs, expected verdicts, and round orders. The
[optimization inventory](OPTIMIZATION-INVENTORY.md) distinguishes the
implemented algorithm families from partial work and separate feature
goals.
