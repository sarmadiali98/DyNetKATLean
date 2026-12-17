# Repeated squaring for the silent closure

For arbitrary snapshot placement, the full region checker represents
silent control edges as a matrix of
SPP packet relations. Each row starts with the outgoing test and assignment
relations and an identity on its diagonal. A square composes compatible
control edges, composes their SPP relations, and unions products with the
same destination. The identity means every round retains shorter paths
while doubling the maximum covered length. Each program's closure matrix
is shared across the residual control sets queried by the outer search.

The checker stops when two consecutive matrices are structurally equal or
when the doubled path length exceeds the finite control/packet carrier.
Lean proves that applying one matrix square equals two applications of the
previous matrix. The finite-carrier bound and fixed-point argument show
that decoding the squared closure gives exactly the existing reference
silent closure. `Full.regionCheck_eq_check` still proves agreement with
`Full.check` for full packet histories.

When both operands consist of a silent block followed by a single terminal
snapshot, the checker compiles each block directly into one SPP. It also
recognizes a common terminal snapshot distributed across a union. Lean
proves that the final snapshot records exactly the output packet of the
silent block, so equality of the two SPPs implies and follows from equality
of the full histories. Star inside the block uses the existing verified
`SPP.star` repeated-squaring operation.

KATch applies the same reflexive repeated-squaring recurrence to one SPP
for a loop body. The matrix path applies the recurrence across
instruction-automaton controls, while the terminal-snapshot path applies
it directly to a packet relation.
[KATch SPP star](https://github.com/julesjacobs/KATch/blob/1af6d337bd45d3d95a32efd89b32fbdd76ee7efa/src/main/scala/SPP.scala#L1007-L1018)

## Paired rerun

```bash
(cd lean && lake build netkat-full-bench)
python3 benchmarks/full/run.py /path/to/built/KATch output/silent-squaring \
  --cpu 4 --regions --baseline-regions /path/to/pre-squaring/netkat-full-bench
```

The harness runs the original 20 pairs on one logical core. The saved
pre-squaring executable measures the verified frontier closure in the same
run. KATch runs 150 JVM warmups per case, then each engine takes seven
samples per case. The harness imposes no time deadline.

### Matrix-only comparison

Before adding the direct terminal-snapshot path, the matrix-only build ran
all 20 cases against the same saved frontier executable on CPU 4 with the
same warmed JVM protocol. All 700 observations matched the expected
verdicts. Matrix squaring had a lower median on 3 of 20 cases and took a
median **1.64×** the frontier time across case-level ratios. The 16-step
chain took **59.73 ms** with matrix squaring and **7.82 ms** with the
frontier. The matrix computes closure relations between every pair of
reachable controls, which is more work than compiling this chain's single
silent block to one packet relation.

[Matrix-only medians](results/silent-squaring-matrix/summary.csv) · [Raw observations](results/silent-squaring-matrix/observations.csv) · [Run manifest](results/silent-squaring-matrix/manifest.json)

### Final checker comparison

The checker with the single-SPP path and matrix fallback completed all 20
cases. All 700 observations returned the expected verdict. The manifest
records the same case hashes and CPU as the previous frontier run. The new
checker won 11 of 20 cases against the saved frontier executable. The
median case-level ratio was **0.987×** the frontier time, with ratios from
**0.166× to 2.577×**. It won eight cases against warmed KATch and took a
median **1.08×** KATch time.

| Case | Frontier (ms) | Matrix-only (ms) | Final checker (ms) | Warmed KATch (ms) |
|---|---:|---:|---:|---:|
| Silent chain with 8 possible snapshots | 1.839 | 8.897 | 0.428 | 0.408 |
| Silent chain with 16 possible snapshots | 8.096 | 59.725 | 1.481 | 0.849 |
| 16-step chain with one snapshot missing | 8.311 | 60.412 | 1.382 | 1.326 |
| Three-field snapshot branching | 1.047 | 3.901 | 0.259 | 0.408 |

Matrix-only medians come from the separate matrix-only run. The other
three columns come from the final paired run. The upstream cycle
comparison took 2.132 ms with squaring versus 0.828 ms with the frontier.
It uses the matrix path because one operand records snapshots inside a loop.

[Final medians](results/silent-squaring/summary.csv) · [Raw observations](results/silent-squaring/observations.csv) · [Run manifest](results/silent-squaring/manifest.json)
