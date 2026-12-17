# Star commutation and long silent chains

## Baseline profile

The baseline is the native executable from the [symbolic outer search
rerun](REGIONS.md), identified by the same SHA-256 as that run's
`lean_executable_sha256`. GDB collected 160 stacks on logical CPU 4, with
pseudorandom interrupts 6 to 22 ms apart. Three samples in each case were
from initialization. The other 157 stacks per case are summarized below.
Counts are inclusive and can overlap.

| Stack contains | KATch test commutation after star | Silent chain with 16 possible snapshots |
|---|---:|---:|
| Silent SPP closure | 78 | 133 |
| Inserting or merging closure diagrams | 40 | 85 |
| Compiling the silent instruction table | 32 | 14 |
| Constructing the final-packet relation | 59 | 80 |
| Snapshot-region partitioning | 22 | 0 |
| SPP intersection or difference | 21 | 1 |

The symbolic outer search rebuilt the silent closure for final-packet
comparison after computing the same closure for snapshot transitions. It
also rebuilt instruction tables when the same program was explored at a new
residual pair. The star commutation case repeatedly exercised both paths
and also split overlapping snapshot relations. In the silent chain,
whole-closure expansion propagated existing relations again in each round,
and union and insertion work dominated the samples.

KATch instead compiles the silent component of the loop into one SPP.
It begins with the identity union the loop body, then squares the relation
until the interned result has the same identity. Its derivative through
star composes that closure with the next-snapshot relation. The optimized
Lean checker propagates through the instruction automaton and now limits
each round to new relation fragments. This structural distinction explains
why the two tools do different amounts of work on a long silent loop.
[KATch derivatives through star](https://github.com/julesjacobs/KATch/blob/1af6d337bd45d3d95a32efd89b32fbdd76ee7efa/src/main/scala/Bisim.scala#L159-L209) · [KATch SPP star](https://github.com/julesjacobs/KATch/blob/1af6d337bd45d3d95a32efd89b32fbdd76ee7efa/src/main/scala/SPP.scala#L1007-L1018)

## Verified changes

- Compile each program's silent graph once and share it across residual
  control sets. A cache lookup returns the same diagram as compiling the
  requested graph row directly.
- Cache a plan for each residual pair. The plan contains both transition
  partitions and final-packet relations built from the same silent closures.
  Lean proves that cached exploration returns the original reachable regions.
- Expand only newly reached pieces of the silent relation. Union fragments
  by destination control before subtracting the visited region. Group final
  fragments and duplicate snapshot targets before splitting relations.
  Lean proves that grouping preserves the denoted relation and that decoding
  a symbolic silent closure yields the reference silent closure.

The public agreement theorem is still `Full.regionCheck_eq_check`. The
search bounds are finite-carrier bounds. There is no history-length cutoff.

In the earlier concrete-outer checker, a separate sample on star
commutation found instruction-table compilation on 3 of 157 stacks and
no region intersection or difference. In the optimized region checker,
snapshot partitioning appeared in 1 of 157 star-commutation stacks.
Final-packet relation construction appeared in 3. In the optimized chain
sample, 92 of 157 stacks still showed silent frontier exploration and 51
showed visited-region subtraction. The short optimized runs and the
overlap between categories make these diagnostic percentages rather
than per-operation time measurements.

## Paired rerun

The original 20 inputs were rerun on logical CPU 4 with OpenJDK 25.0.5.1.
The saved baseline region executable and the optimized executable ran in
rotation with both other Lean engines and KATch. KATch ran 150 warmup
checks per case in one JVM, then all five engines took seven measured
samples per case. The harness imposed no time deadline. All 700 measured
verdicts matched the expected results.

| Case | Before (ms) | After (ms) | Warmed KATch (ms) | Before / after |
|---|---:|---:|---:|---:|
| KATch test commutation after star | 6.069 | 1.167 | 4.152 | 5.20× |
| Silent chain with 16 possible snapshots | 59.615 | 7.695 | 0.631 | 7.75× |
| Silent chain with 16 snapshots, last snapshot missing | 59.350 | 8.065 | 0.699 | 7.36× |
| Three-field snapshot branching | 4.880 | 1.040 | 1.262 | 4.69× |

The optimized region checker beat the baseline in all 20 cases, with
a median per-case speedup of **3.62×**. It beat the reference in 18 cases
and KATch in six. The 16-step chain still takes about **12.2×** the warmed
KATch time. The star-commutation baseline is the same executable as in the
prior report. Its median varied between the two runs, so the speedup above
uses the paired measurements from this run.

To run the paired comparison with an earlier native executable:

```bash
(cd lean && lake build netkat-full-bench)
python3 benchmarks/full/run.py /path/to/built/KATch output/full-regions-cached \
  --cpu 4 --regions --baseline-regions /path/to/earlier/netkat-full-bench
```

[Case medians](results/regions-cached/summary.csv) · [Raw observations](results/regions-cached/observations.csv) · [Run manifest](results/regions-cached/manifest.json)
