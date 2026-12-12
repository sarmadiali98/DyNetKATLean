# NetKATLean versus KATch on dup-free equivalence

We compared the two tools on 32 finite-domain queries using five fresh
processes per engine and query, on one pinned core of an Intel Core i5-8500
running Ubuntu 26.04.1 LTS. Every completed invocation agreed with the
independent finite-relation oracle. Within the five-second wall deadline,
KATch completed 160/160 invocations (32/32 cases). NetKATLean completed
100/160 (20/32 cases). Each case either completed in all five blocks or
timed out in all five blocks. There were no verdict disagreements or
operational errors. Among the 20 fully paired cases, NetKATLean had the
lower paired-median fresh-process wall time on 14 and KATch on six.
The results show a fresh-process latency advantage for NetKATLean on
some small inputs and a completion advantage for KATch on the larger
graph cases under this budget.

## Representative equivalent queries

Values are milliseconds, as medians of five fresh processes. API time
starts at the parsed AST and includes symbolic compilation. Wall time
starts before process creation and ends after the process exits.
The last column identifies queries with no completed Lean times.

| Query | NetKATLean API | KATch API | NetKATLean wall | KATch wall | NetKATLean timeouts |
|---|---:|---:|---:|---:|---:|
| Chain, 8 nodes | 24.0 | 174.4 | 64.6 | 463.3 | 0/5 |
| Chain, 16 nodes | 406.6 | 204.5 | 448.0 | 496.5 | 0/5 |
| Chain, 32 nodes | | 266.7 | | 575.2 | 5/5 |
| Grid, 3×3 | 77.7 | 196.3 | 118.9 | 496.2 | 0/5 |
| Grid, 4×4 | 984.6 | 239.4 | 1,026.6 | 545.5 | 0/5 |
| Grid, 6×6 | | 442.7 | | 774.7 | 5/5 |
| Independent writes, one field | 0.83 | 152.2 | 42.0 | 431.9 | 0/5 |
| Independent writes, four fields | 683.8 | 172.1 | 725.0 | 458.5 | 0/5 |
| Topology Zoo, Belnet2003 | 4,834.1 | 266.3 | 4,875.3 | 578.4 | 0/5 |
| Topology Zoo, Cogentco | | 4,026.3 | | 4,414.2 | 5/5 |

The 12 timed-out NetKATLean cases are both verdict classes for each of
the 32-, 64- and 128-node chains, the 6×6 and 8×8 grids, and Cogentco.
A timeout records right-censored wall time. The table leaves the missing
API and wall medians blank.

## Warmed API measurements

KATch had lower median API time on all 12 eligible cases and in all 60
paired process blocks. The per-case paired-median speedup for KATch
ranged from 2.0× to 136×. For example, the 8-node equivalent chain
took 24.02 ms in NetKATLean and 0.87 ms in KATch after warmup, compared
with 64.6 ms and 463.3 ms respectively for a complete fresh process.
The warmed measurements use separate processes and discard 64
iterations. Within their 21 retained samples, the median across
KATch process blocks of the last-ten/first-ten median ratio was
0.925 (range 0.472–2.948). We report the regime as warmed, with
the observed between-process ranges, without assuming steady state.

## Domain-guard sensitivity

A separate fresh-process pass removed the redundant domain guard from
both engines on all 24 graph queries. KATch completed all 24. NetKATLean
completed 12 and timed out on the same 12 cases as in the primary run.
Every completed verdict agreed with the oracle. This check separates the
observed completion pattern from the cost of the extra domain guard.

## Figures and data

- [Fresh-process wall latency and timeouts](results/fresh-process.svg).
  Points are medians of completed processes. Triangles mark cases
  with one or more timeouts and sit at the five-second deadline.
- [Warmed API time ratios](results/warmed-api.svg). Points are
  paired medians and bars span the five process-level ratios.
  The filled and open markers denote equivalent and inequivalent cases.
- [All per-case medians, paired ratios and completion counts](results/summary.csv).
- [Evidence archive](results/evidence.tar.gz) with the manifest, generated
  inputs, raw observations and subprocess logs for both passes.
- [Full method and reproduction](README.md).

## Presentation follow-up without deadlines

The later [single-run grid extract](results/no-deadline-grids/README.md)
archives the no-deadline 6×6 and 8×8 observations used in the presentation,
including inputs, logs, raw timings, and the source campaign manifest.
These preliminary observations are separate from the repeated campaign above.
