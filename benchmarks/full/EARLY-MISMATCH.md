# Early mismatch detection in region search

At each reachable frontier, the region checker now compares the final-packet
relations on every input region before partitioning any successor snapshots.
A cached residual plan contains both final relations and a memoized thunk
for the successor partition. The thunk shares the already computed
silent closures with the final relations. A mismatch discards the frontier
before forcing the thunk. On a matching frontier, the checker expands
the same regions, discards previously visited packets, and continues with
the existing finite search bound.

`RegionSearch.checkCached_eq` proves that this Boolean search equals
checking all regions of the exhaustive search. The induction uses the
certified cache equations and the fact that exhaustive search retains
every obligation already discovered. If a frontier check fails, the
corresponding obligation remains in the exhaustive result. If all checks
pass, the next frontier is exactly the original novel successor set.
This preserves `Full.regionCheck_eq_check`. Regressions exercise a mismatch
before any snapshot and a mismatch reachable only after a snapshot.
[Frontier proof](../../packages/NetKATLean/NetKATLean/Full/RegionSearch.lean) ·
[Region checker](../../packages/NetKATLean/NetKATLean/Full/Regions.lean)

For `upstream-cycle-delete-dup`, the left star can terminate immediately
without making a write. The right star can make a silent write and
terminate without taking a snapshot. Their initial final-packet relations
already differ. Separate GDB breakpoint counts for one query showed the
following work before each checker returned false.

| Native function | Guarded ingress | Early mismatch |
|---|---:|---:|
| `partitionTransitions` | 3 | 0 |
| `agreesAt` | 1 | 1 |
| `applyFrontier` | 6 | 2 |

[Breakpoint counts](results/early-mismatch/cycle-breakpoint-counts.csv) ·
[Breakpoint script](results/early-mismatch/count-cycle.gdb.py)

## Paired results on CPU 4

The saved comparator is the executable from the
[guarded-ingress run](results/guarded-ingress/manifest.json). The executable
hash, 20 workload hashes, expected verdicts, pinned KATch revision and JAR,
and OpenJDK 25.0.5.1 version were verified. The harness warmed one KATch JVM
with 150 checks per case, then rotated five engines sequentially on logical
CPU 4. It recorded seven samples per case and engine with no deadline.
All 700 verdicts matched.

| Case | Guarded ingress (ms) | Early mismatch (ms) | Warmed KATch (ms) |
|---|---:|---:|---:|
| `upstream-cycle-delete-dup` | 0.749 | 0.593 | 0.088 |
| `upstream-small-dup-vs-same-output` | 0.216 | 0.146 | 0.053 |
| `upstream-small-nonempty-history` | 0.340 | 0.272 | 0.180 |
| `upstream-e4-vs-e5` | 0.661 | 0.728 | 0.726 |
| `upstream-small-commute-after-star` | 1.104 | 1.233 | 0.886 |

The cycle took 21% less checker time and remained the largest absolute
gap to warmed KATch. The candidate had lower medians on 10 of 20 queries.
The median of the candidate-to-baseline ratios was 99.6%. The largest
observed relative slowdown was 11.7% on test commutation after star. The
candidate beat warmed KATch on 9 of 20 cases in this run. These
measurements cover only the existing direct-equivalence suite.
[Case medians](results/early-mismatch/summary.csv) ·
[Raw observations](results/early-mismatch/observations.csv) ·
[Run manifest](results/early-mismatch/manifest.json)

```bash
(cd lean && lake build netkat-full-bench)
python3 benchmarks/full/run.py /path/to/built/KATch output/early-mismatch \
  --cpu 4 --regions --baseline-regions /path/to/guarded-ingress/netkat-full-bench
```

For breakpoint counts, export `DYNETKAT_PROFILE_INPUT` with the absolute
path to the generated `upstream-cycle-delete-dup.postfix` input. For each
binary, run GDB 17.1 with `-q -nx -batch -x` and the breakpoint script
above. The script pins the inferior to CPU 4. Run these counts separately
from the timed replay.
