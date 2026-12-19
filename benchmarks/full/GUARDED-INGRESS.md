# Ingress-restricted closure for terminal snapshots

The single-SPP terminal-snapshot compiler now recognizes a silent sequence
whose ingress ends in a field equality or a complete packet test and whose
next operation is a star. For schemas with at most two fields, it reuses
the verified `SPP.seqStar` path. Other stars use the existing SPP squaring
path. The choice depends on the syntax and schema.

The prefix-first computation starts with the compiled ingress relation.
After round `m`, it relates each original input to every packet reached
from one of its ingress outputs in at most `m` steps of the loop body.
`SPP.reach_succ` proves that union with one more body composition establishes
the next round. Structural equality of successive diagrams certifies a
fixed point via `SPP.stable`. The bound `n^d` comes from finite packet
reachability. The result retains input-to-output correlation even when
different inputs pass the same guard or when the loop changes the guarded
field. The existing terminal-snapshot certificate uses the resulting
`SPP.Cert (Semantics p)`, so `Full.regionCheck_eq_check` still applies.
[Verified closure](../../packages/NetKATLean/NetKATLean/Core/SPP.lean) ·
[Terminal compiler](../../packages/NetKATLean/NetKATLean/Full/TerminalSnapshot.lean)

## Paired results on CPU 4

The saved baseline native executable matches the
[frontier-shared manifest](results/frontier-shared/manifest.json). The
20 inputs and their expected verdicts matched the saved run. Both builds
were measured with the reference and hybrid Lean checkers and the same
pinned KATch JAR. One OpenJDK 25.0.5.1 JVM ran 150 KATch warmups per case.
All five engines ran sequentially on logical CPU 4 in rotated order,
with seven samples per case and no deadline. All 700 verdicts matched.
Checker times below exclude parsing and process startup.

| Case | Frontier-shared (ms) | Guarded ingress (ms) | Warmed KATch (ms) | Lean speedup |
|---|---:|---:|---:|---:|
| `silent-chain-4` | 0.194 | 0.146 | 0.215 | 1.33× |
| `silent-chain-missing-4` | 0.186 | 0.143 | 0.213 | 1.30× |
| `silent-chain-8` | 0.431 | 0.301 | 0.287 | 1.43× |
| `silent-chain-missing-8` | 0.413 | 0.290 | 0.354 | 1.42× |
| `silent-chain-16` | 1.399 | 0.814 | 0.672 | 1.72× |
| `silent-chain-missing-16` | 1.423 | 0.731 | 1.306 | 1.95× |

The new build had lower medians than the baseline on all 20 queries.
Only the six chain cases exercise the new path in this suite. Small
timing differences on the other queries do not establish speedups from
the closure change. Lean had lower medians than warmed KATch on 11 of 20
queries. KATch remained faster on the equivalent 8- and 16-step chains,
and the upstream cycle with `dup` removed remained the largest absolute
loss at 0.720 ms in Lean versus 0.152 ms in KATch. These are direct
equivalence measurements on the existing suite. Performance on guarded
stars with wider ingress relations or cyclic bodies needs additional
workload evidence.
[Case medians](results/guarded-ingress/summary.csv) ·
[Raw observations](results/guarded-ingress/observations.csv) ·
[Run manifest](results/guarded-ingress/manifest.json)

```bash
(cd lean && lake build netkat-full-bench)
python3 benchmarks/full/run.py /path/to/built/KATch output/guarded-ingress \
  --cpu 4 --regions --baseline-regions /path/to/frontier-shared/netkat-full-bench
```
