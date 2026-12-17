# Full NetKAT with symbolic outer search

`Full.regionCheck` starts with a single region representing all input packets.
A work item pairs two sets of residual controls with an SPP for the packets
at which they must agree. It computes silent transition relations from
those controls, then partitions **input/snapshot pairs** by the exact sets of
residuals that each side can reach. Each split uses verified SPP intersection
and difference. The checker takes the forward image of the current region
only after this partition, so two snapshots produced by different inputs
cannot be paired by mistake.

The worklist subtracts the region already seen for each residual pair. At
each reachable pair it compares the two final-packet relations restricted
to its reachable inputs. Complete packet values are not enumerated at
initialization or at a snapshot boundary. The individual decision diagram
operations can still traverse the branches of a finite field domain.

Lean verifies the packet-relation operations, the exact snapshot partition,
and the worklist saturation over reachable packet regions. The proof uses a
concrete finite carrier to justify the search bound. That carrier exists only
in the proofs; its cardinality is calculated from the number of controls and
the schema dimensions. There is no bound on history length.
`Full.regionCheck_eq_check` proves agreement with the reference checker.

The previous `Full.symbolicCheck` entry point remains available for comparing
the concrete outer search with the symbolic outer search on the same
workload.

## Rerun

```bash
(cd lean && lake build netkat-full-bench)
python3 benchmarks/full/run.py /path/to/built/KATch output/full-regions --cpu 4 --regions
```

The `--regions` option adds the symbolic outer checker to the same suite of
20 pairs. See [workload provenance and the JDK setup](README.md). The runner
pins the tools to one core, warms KATch's JVM with 150 checks per case,
records seven samples per engine and case, and imposes no deadline.

## Results

All **560** measured checks returned the expected verdict. The input hashes
match the original 20-case suite. The run used OpenJDK 25.0.5.1 on logical
CPU 4, with 150 warmups per case in a single JVM and seven measured samples
per engine and case.

The symbolic outer search beat the previous symbolic checker on **19 of
20 cases**, with a median case-by-case speedup of **1.98×**. It beat the
reference on **6 of 20** and took a median **1.18×** the reference time.
KATch had the lowest case median in all 20, with the new checker taking a
median **4.52×** KATch time. The one regression against the previous
symbolic checker was KATch's test commutation after star, from 7.265 ms to
11.074 ms.

| Case | Full reference (ms) | Previous symbolic (ms) | Symbolic regions (ms) | Warmed KATch (ms) |
|---|---:|---:|---:|---:|
| `dup*` vs 12-step approximation | 10.563 | 12.341 | 4.247 | 1.622 |
| Silent chain with 16 possible snapshots | 86.582 | 153.381 | 59.522 | 0.635 |
| Three-field snapshot branching | 46.543 | 49.622 | 5.133 | 0.485 |
| KATch test commutation after star | 3.250 | 7.265 | 11.074 | 0.967 |

[All case medians](results/regions/summary.csv) · [Raw observations](results/regions/observations.csv) · [Run manifest](results/regions/manifest.json)
