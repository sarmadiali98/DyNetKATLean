# DyNetiKAT v1.1 FatTree reproduction

The matrix follows the pinned artifact's `run_fattree.sh` and the paper's experimental evaluation. In each of ten repetitions, the runner dispatches the four workloads in the released order for each of the six scales. The workloads are Reachability-I, Reachability-II, Waypointing, and All Properties. Each run starts a new process with its original JSON. The released driver supplies `-s` and omits `-p`. Every run therefore includes the historical preprocessing workflow and emits its internal timing summary. Serial dispatch of the 240 invocations leaves the artifact's internal parallelism intact.

The pinned implementation has nine queries in All Properties. The paper describes one thread per property, while the released script omits the worker flag. This reproduction uses `-t 9` for All Properties and the released CLI's default pool size for the three individual workloads. The explicit flag controls both the preprocessing and property pools. The evidence records the workers used on this host.

The evaluation reports averages of ten runs. This reproduction retains external monotonic wall time, GNU time resource counters, and the historical Total, Preprocessing, and NetKAT fields. NetKAT is the maximum per-property NetKAT interval. Internal total less preprocessing is an elapsed residual that includes other work within the historical timer. The original figure's separate reasoning and decision segments cannot be reconstructed exactly from these aggregate CLI fields. The uninstrumented runs carry the primary reproduction timing. The gate's forensic traces retain the phase decomposition.

The comparison host is Ubuntu 26.04.1 LTS on an Intel Core i5-8500 with six cores and six threads and 30.7 GiB RAM. The paper reports Ubuntu 20.04 LTS, an Intel i9-9980HK and 64 GB RAM. The runtime is reconstructed, with the strongest recovered old-NetKAT candidate and the documented compatibility adaptations. The original experiment's published timing is suitable for qualitative scaling comparison. Absolute timings here describe this host and runtime.

The released archive supplies the generator and driver. The matrix uses the existing verified corpus generated from the pinned generator, with all input hashes fixed in the run manifest. The original authors' machine state and generated files are unavailable. Each observation records its workload identity, exact effective input digest, configured worker policy, tool command, verdict vector, and the digest of the run manifest. The runner retains logs and an append-only ledger in the external directory.

```bash
python3 -m unittest discover -s scripts -p test_v11_paper_reproduction.py
python3 scripts/v11_paper_reproduction.py /tmp/dnk-v11-paper-reproduction
```
