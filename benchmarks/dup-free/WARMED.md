# Dup-free NetKATLean and KATch after JVM warmup

[Report](../../output/pdf/NetKATLean-KATch-warmed.pdf) · [32 pairs](results/warmed/cases.csv) · [Paired observations](results/warmed/paired-blocks.csv) · [All timed paper translations](results/warmed/direct.csv) · [No-deadline rerun](../../output/unlimited/STATUS.md)

## Scope and sources

The 32 custom pairs measure two implementations of finite, dup-free policy
equivalence. They include graph and pipeline examples. The graph inputs
encode adjacency, not the published forwarding tables. Keep their aggregate
separate from the experiments below.

The source for the additional workloads is the [pinned KATch paper script](https://github.com/cornell-netlab/KATch/blob/c47e7419c5b78f48361faeeaadfbe56b430eb224/scripts/paper-exper.sh)
and its imported NKPL files. The [published paper](https://julesjacobs.com/pdf/katch.pdf)
uses Figures 10, 11 and 12 for the three groups that the artifact calls
fig09, fig10 and fig11. All file references below use artifact directory
names. The paper reports sizes through 100. The script selects 11 flips,
10 increments and 15 nondeterministic assignments. The text discusses
Flip through 10 for the comparison. We retained the extra script case.
The 33 links under fig10-less-cogentco repeat other files. They omit both
Cogentco and Kdl in this revision. See [aliases](results/warmed/aliases.csv).

## Timing design

The experiment uses Lean 4.19.0 and the KATch assembly built from c47e741
on OpenJDK 25.0.5.1. The host is an Intel Core i5-8500 with six cores.
Each pair ran sequentially on the same logical CPU with single-core affinity
and alternating tool order. Pairs for different blocks ran concurrently.
Affinity does not isolate shared cache, memory bandwidth, frequency or
background work. The JVM used a 256 MiB initial heap, a 4 GiB maximum heap,
10 MiB thread stacks and one active processor. This is a single-host
comparison. Do not compare its absolute times with previous cold runs to
estimate JIT cost.

Both adapters parse the same four-line input before every check. The timer
starts with the ASTs present and stops at the Boolean answer. It includes
policy compilation, diagram operations and closure. KATch calls upstream
clearCaches before parsing. Parsing, clearing and JVM startup are outside
the API timer. AST interning and JIT state can survive. Lean creates fresh
query tables. Its benchmark uses FieldDD.check, which tabulates whole
inputs for at most 256 packets. All 32 custom pairs use this backend.
The older symbolic checker handles larger domains. No history or bounded
approximation is used on the 32 pairs. The Python oracle enumerates the
finite packet relation and computes closure by Warshall. The generator
adds the same input-domain tests on both sides for both engines. Every
warmup, training and measurement verdict must equal the oracle.

1. **Fixed repetitions.** Five independent process pairs per case, with
   one pair per CPU. Each process discards 64 calls and measures 21.
   The two Cogentco inputs discard 16 and measure nine because earlier
   calls took several seconds each. No timeouts or eligibility gate.
   Order is randomized using seed 20261214. The JVM was still speeding
   up during some measurement windows. This prompted the second regime.
2. **Sustained JVM.** Five separate JVMs, one on each of CPUs 0 through 4.
   Each first runs 2,500 calls of chain-8-eq, 1,000 of pipeline-3-ne,
   500 of grid-4-ne and 500 of chain-16-ne. These are training inputs
   from the corpus and give KATch deliberate prior exposure. Every JVM
   then processes all 32 cases in a separately shuffled order, seeded by
   15121 plus the CPU index. Each Lean process runs one case batch.
   Both engines discard 32 and measure 31 calls per case, except chains
   64 and 128 and grids 6 and 8 (8 discarded, 11 measured), and Cogentco
   (3 discarded, 5 measured). The lower counts for expensive inputs limit
   run cost. This follow-up is exploratory and was added after observing
   drift. Neither regime certifies a universal steady state.

Times in the case CSV are milliseconds. Per engine we take the median of
measured calls inside a process, then the median of those five medians.
Ratios are computed *inside each pair* as KATch divided by Lean time, then
summarized by the median of the five ratios. A ratio above one favors Lean.
An aggregate is the unweighted geometric mean of case ratios. Each verdict
direction is a case. Neither generated cases nor repeated calls are
independent network samples. The descriptive 95% percentile interval
resamples the five sustained blocks as whole clusters, across all 3,125
ordered samples of five blocks with replacement. It describes sensitivity
to blocks for this fixed suite. Five blocks provide limited resolution and
concurrent execution can correlate their times. No population claim or
significance test is intended.

In paired-blocks.csv the *_tail columns use the last half of measured
calls. Drift is last-half median divided by first-half median, ignoring
the center call. The fixed wall column covers one whole process and the
sustained wall column covers a request batch. The latter includes process
startup for Lean and excludes it for the resident JVM. Wall times include
warmup and are **not** comparable per-call speedups. Nanosecond data in
the original run repeated that wall value on every iteration. Count it only once
per batch. The raw logs also include parsing times.

## Published queries and validation boundaries

**Direct combinatorial translations.** published.py consumes the actual
definitions, expands identifiers and balances associative operators. The
two engines see identical postfix strings. For Flip, values 0 and 1 swap
and every other value is unchanged, so one additional representative
covers all other values independently per field. For Inc, the initial
zero test restricts the bits and carry is initialized before use. The
positive witness follows the little-endian counter to all ones after
2^n - 1 increments. The expected equivalence to the empty relation is
false. For Nondet, each of three fields is overwritten independently
with a choice from 0 through n. The second application has exactly the
same range. Arbitrary initial values do not affect this identity. These
arguments justify the finite encodings over KATch's larger value universe.
No synthetic negative counterparts were added.

**Direct fig10 point queries.** point.py parses the actual topology and
routing imports. Each hop sets a port based solely on switch and destination,
then the link reads the port and changes the switch. Port -1 is the identity.
The next hop overwrites the port before reading it and neither endpoint
observes it. We substitute the link map into routing, retaining every switch.
For a fixed destination we specialize the constant. Otherwise a second
field carries the unchanged destination. Unlisted destinations enable no
hop and the source differs from the target. Switch and destination labels
are renumbered injectively. The final question is emptiness. Recording a
packet with dup changes neither the head nor the existence of a run, so
erasing it here preserves the verdict. This reasoning does not justify
deleting dup in arbitrary equalities. Timing excludes import processing and
this transformation. It is a comparison of the translated policies.

For these two direct suites, one process per tool and case attempted
16 discarded and five measured calls under a 15-second whole-process limit
and a 12 GiB address-space ceiling. Both tools used the same limits.
Completed medians and partial counts are in direct.csv. A timeout is
censoring, not a failed verdict, an API latency of 15 seconds or evidence
that a single call needs that much time. The 264 additional sizes in
extended.csv are coverage probes only. Lean has one CPU second per
process, 6 GiB of address space. KATch uses a resident JVM primed with
100 calls each on size 3 of all three families, with no per-query deadline.
These asymmetric probes must not be used for timing comparisons or a
relative completion-rate claim.

**Fig09 reductions and fig10 checks.** routed.py validates the grammar for
the imported tables. With destination fixed, the switch transition is a
partial function. Starting at the selected switch, follow successors to a
missing edge or the first repeated switch. Number discovered switches in
order, preserving any back edge. Induction on path length gives the same
switch sequence modulo this renaming. The key (length, back edge, target)
selects a shared one-field test of reachability, or with target -1, a check
that star has exactly the discovered support. Destination-free questions
union the supports over destination choices, including zero hops. For the
two top-before-routing cases, any outgoing port or port -1 can be the first
choice. Subsequent steps use the routing table. The initial switch remains
reachable. The projected support must equal the declared range or named
group, including disconnected-node exclusions.

This preprocessing already computes paths. Checking the reduced obligations
with both engines verifies the reductions' subqueries, not end-to-end
performance on the original networks. The Python translation is not
formally verified. The two compressed row maps record original file stems,
line numbers, parameters, and obligation keys. Sources and import hashes
are in dnk-routes/sources.json. The naive map includes 25 fig10 checks.
The original native KATch screen ran 596 files with an eight-second
watchdog per file, restarting the JVM after a timeout. It validates source
assertions only. It does not reproduce the paper's timeout settings or
compare the native runtime with Lean.

**Slicing.** All 13 source pairs use disjoint destination sets and neither
routing nor topology changes destination. Both tools check disjointness
using membership classes. Every nonempty execution must therefore stay
in one slice. The empty execution is present on both sides. This is a
sufficient argument for equality even with histories. NetKATLean did
not run the original history equality. Of ten tutorial checks, seven
dup-free examples are separate smoke tests. Three explicit history
queries and visualization directives are outside the dup-free comparison.

## Matched coverage follow-up

For coverage across the whole size range we replaced the asymmetric probe
with a new screen. Planned matched outcomes cover the
25 point translations and every size 1 through 100 in each of the three
synthetic families. We shuffled these 325 cases with seed 325, assigned
them round-robin to six pinned CPUs and alternated engine order. Each
engine received three seconds of elapsed time to return one answer.
The Lean budget includes launching the compiled process. KATch serves
a request in a JVM preconditioned with 300 checks each of Flip, Inc and
Nondet at size 3. A timed-out JVM is killed and retrained before the next
request. Both budgets include parsing and transferring a result. This
answers a deadline question, not a comparison of steady-state API times.
The matched screen is the coverage result to use. Keep the asymmetric
probe only as an audit trail.

## Reproduction on Linux

Build Lean and the KATch assembly as in the [harness README](README.md).
The benchmarked tree includes uncommitted changes. Use the benchmarked
working tree based on cbfeb13. Inspect
the executable and source hashes in dnk-warmed/manifest.json. The
campaign needs six accessible CPUs numbered 0 to 5, Java with javac,
Python 3, taskset and prlimit. From the repository root set K and JAR
to the pinned checkout and adapter assembly, respectively. Use a new
directory R for every campaign. The following commands reproduce the
protocols. Scheduling across suites can change timing. In the recorded
campaign a core began sustained tests once its fixed queue was empty,
and published work used free cores, including CPU 5. Some instrumentation
and validation overlapped. For a new study use an otherwise idle host.

```bash
set -e
D=benchmarks/dup-free
R=$(mktemp -d)
S="$D/results/warmed"
mkdir -p "$R/dnk-hot" "$S"
python3 "$D/warmed.py" "$R/dnk-warmed" "$K" "$JAR"
javac -cp "$JAR" -d "$R/dnk-hot" "$D/BatchKatch.java"
for i in 0 1 2 3 4; do
  python3 "$D/sustained.py" "$R/dnk-warmed" "$JAR" "$R/dnk-hot" "$i" &
done
wait
python3 "$D/analyze_warm.py" "$R/dnk-warmed" "$R/dnk-hot" "$S"
python3 "$D/published.py" "$K" "$JAR" "$R/dnk-fig11"
python3 "$D/native_checks.py" "$K" "$JAR" "$R/dnk-native"
python3 "$D/routed.py" "$K" "$R/dnk-routes"
python3 "$D/obligations.py" "$K" "$JAR" "$R/dnk-routes"
python3 "$D/extended.py" "$K" "$JAR" "$R/dnk-extra" prepare "$R/dnk-fig11"
python3 "$D/point.py" "$K" "$R/dnk-extra/point"
for i in 0 1 2 3 4 5; do
  python3 "$D/extended.py" "$K" "$JAR" "$R/dnk-extra" "$i" &
done
wait
python3 "$D/matched.py" "$R" "$JAR" "$R/dnk-matched"
python3 "$D/audit_published.py" "$K" "$R" "$S"
mkdir -p output/pdf
python3 "$D/report_warm.py" "$S" output/pdf/NetKATLean-KATch-warmed.pdf
```

The PDF step uses ReportLab and DejaVu fonts. Regenerating the old matched screen requires a fresh run.

## No-deadline follow-up

The interrupted session lost the temporary iteration logs. The summary
CSVs and paired block observations for the 32 custom pairs survived.
The linked PDF describes the earlier capped study. Its planned archive
was not finalized. For the new published-suite validation run the
following from the repository root. Completed cases persist under
output/unlimited and are skipped on restart with the same build.

```sh
python3 benchmarks/dup-free/unlimited.py "$K"
python3 benchmarks/dup-free/live_results.py
```

The new ledger supersedes the interrupted matched screen. The original
timing tables remain separate. The validation run does not impose a wall
or CPU deadline. See STATUS.md for the memory settings.
