# Adaptive silent closure

The checker first tries the certified single-SPP path for two policies that
both factor into a silent block followed by a terminal snapshot. Otherwise
it makes an independent choice for each operand using the silent control
graph. The graph includes test and assignment edges and leaves out the
observable `dup` edges. Packet predicates can eliminate edges at runtime,
so the graph conservatively describes the possible control pairs.

The checker chooses matrix squaring if the graph has an explicit self-loop
and every two-hop silent edge is already present or is an identity edge.
With the identity edges included, this means that squaring the Boolean
control graph adds no new control pairs. Matrix squares can then grow the
packet relation carried by a pair without making the control matrix
denser. In other cases the checker uses the frontier, which propagates
only newly reached regions. The rule uses the program structure alone.

Lean proves that decoding the selected closure gives the reference silent
closure in both branches. This feeds the existing proof of
`Full.regionCheck_eq_check`. The same equivalence proof covers queries
where the two operands use different closure algorithms.

## Reproduction

```bash
(cd lean && lake build netkat-full-bench)
python3 benchmarks/full/run.py /path/to/built/KATch output/adaptive-closure \
  --cpu 4 --regions --baseline-regions /path/to/pre-adaptive/netkat-full-bench
```

The saved pre-adaptive executable keeps the same single-SPP path and uses
matrix squaring for all remaining queries. Use the original 20 cases, a
single warmed JVM with 150 warmups per case, and seven samples per engine
per case. The runner imposes no time deadline.

## Results

All 700 timed checks returned the expected verdicts. The input hashes
match the previous squaring run. The paired run on CPU 4 used OpenJDK
25.0.5.1 and verified the baseline executable's SHA-256 against the
previous run's manifest.

Eight cases took the single-SPP path. The other twelve used frontier
closure on both operands. A separate Lean regression exercises matrix
squaring and frontier closure together by comparing a silent assignment
star with identity plus the assignment.

The adaptive checker had a lower median in 15 of the 20 cases than the
pre-adaptive checker. Across case-level median ratios it took **0.955×**
the baseline time, with ratios from **0.370× to 1.722×**. Warmed KATch had
the lower median on 13 cases. The median adaptive-to-KATch ratio was
**1.48×**.

| Case | Pre-adaptive (ms) | Adaptive (ms) | Warmed KATch (ms) |
|---|---:|---:|---:|
| Upstream cycle with duplication removed on one side | 2.253 | 0.834 | 0.098 |
| Upstream star commutation | 1.311 | 1.375 | 2.911 |
| Unbounded duplication vs 12-step approximation | 0.995 | 1.714 | 1.849 |
| Silent chain with 16 possible snapshots | 1.446 | 1.366 | 0.628 |

The 16-step chain uses the same single-SPP implementation in both
executables. Its paired timings reflect variation between measurements.

[Case medians](results/adaptive-closure/summary.csv) · [Raw observations](results/adaptive-closure/observations.csv) · [Per-case choices](results/adaptive-closure/choices.csv) · [Run manifest](results/adaptive-closure/manifest.json)
