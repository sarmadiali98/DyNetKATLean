# Frozen 384-case dup-free comparison

This is the paper artifact's benchmark baseline. It consists of 32 custom
cases, 300 synthetic KATch cases, 25 published routed translations, and
27 guarded routed cases. The lock records the input hashes, expected
verdicts, and three randomized round orders. A revised workload should
use a new corpus lock and a separate results directory.

- [Corpus lock](results/spp-frozen-384/corpus.json)
- [Per-case medians and ranges](results/spp-frozen-384/summary.csv)
- [Raw checker and wall times](results/spp-frozen-384/observations.csv)
- [Source, toolchain, and machine provenance](results/spp-frozen-384/manifest.json)
- [Remaining per-case losses](results/spp-frozen-384/losses.csv)
- [Optimization inventory](OPTIMIZATION-INVENTORY.md)
- [Lean API and extension guide](../../docs/NETKATLEAN_SPP.md)

## Reproduce

Use Linux, Git, Python 3, a JDK with javac, sbt, and the repository's
Lean toolchain. Select an available logical CPU. The published run used
CPU 4. Build the separate KATch checkout with the benchmark entry point.

```sh
repo=$(pwd)
git clone https://github.com/cornell-netlab/KATch.git /tmp/frozen-katch
git -C /tmp/frozen-katch checkout c47e7419c5b78f48361faeeaadfbe56b430eb224
(cd /tmp/frozen-katch && sbt -batch \
  "set Compile / unmanagedSources += file(\"$repo/benchmarks/dup-free/KatchBenchmark.scala\")" \
  assembly)
(cd lean && lake build NetKATLean netkat-spp-bench)
python3 benchmarks/dup-free/spp.py /tmp/frozen-katch output/reproduced-384 4 \
  --suite all --rounds 3 --compare-forward --compare-backward
python3 benchmarks/dup-free/spp_repeated_report.py output/reproduced-384
python3 benchmarks/dup-free/audit_frozen.py output/reproduced-384
```

The audit checks the frozen corpus, expected verdicts, measured pairings,
rounds, and warmup records. To validate the archived evidence alone, run
`python3 benchmarks/dup-free/audit_frozen.py`. The manifest records
hashes of the observed binaries and sources for provenance. Rebuilding
on a different host may produce different executable bytes.

## Timing contract

Adaptive Lean and KATch each run on all 384 inputs in each round. The 52
routed cases also run both fixed Lean directions. Both engines use the
same logical core. A single persistent KATch JVM receives 1,600 warmup
requests. Fresh Lean processes use the executable's internal checker
clock. Checker time excludes parsing and startup, includes direction
selection, and is reported separately from batch wall time. There is no
elapsed-time or CPU-time deadline. Lean address space and JVM heap are
capped at 4 GiB.

Summaries report per-case medians and ranges across three rounds. Report
pairwise geometric means by workload and show remaining losses alongside
wins. The Lean correctness theorem relates the checker to Lean policy semantics.
The artifact audit separately verifies the input hashes and recorded verdicts.

## Freeze results

All 2,616 timed checks matched the expected verdict. Lean won 258 cases
by per-case median checker time. The 126 remaining losses comprise
52 Flip, 54 Increment, 14 custom, four published routed, and two guarded
reachable controls. Lean won all 18 guard-blocked cases.

| Case | Previous Lean (ms) | Frozen Lean (ms) | Warmed KATch (ms) |
|---|---:|---:|---:|
| flip-11 | 0.617 | 0.496 | 0.309 |
| flip-100 | 10.576 | 8.554 | 11.156 |
| inc-50 | 101.463 | 91.264 | 94.403 |
| inc-32 | 44.350 | 38.375 | 25.650 |

The freeze pass fused two negated equality tests on the same field and
used the proved sparse emptiness operation for general comparisons
against drop. The Flip trace spent about 0.57 ms compiling the left
policy. The Increment trace spent about 73 ms out of 94 ms in 51
squarings. The Increment ablation did not establish a repeatable
improvement on inc-50, despite its lower time in the frozen sweep.
The tested binary row-reuse change was excluded after the ablation.

[Profile of the previous build](results/spp-frozen-384/prechange-phase-trace.log) ·
[Same-core before-and-after ablation](results/spp-frozen-384/build-ablation.csv)

## Repository verification

Run `bash scripts/verify-release.sh` to build and check the packages and
integration tests. The integration Docker target also builds the SPP
benchmark executable. The GitHub integration job audits the archived
evidence before building the image. New benchmark runs go under the
ignored `output/` directory. The frozen evidence lives under
`benchmarks/dup-free/results/spp-frozen-384/`.
