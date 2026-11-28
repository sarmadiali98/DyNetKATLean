# Campaign D · six logical CPUs

Campaign D completed 960 observations in 300 execution blocks. All 24
configurations have ten matched pairs per timing mode and matching verdicts.
All 110 tool invocations exceeding 300 seconds completed successfully.

| Scope | End-to-end | Checking only |
|---|---:|---:|
| All configurations | 215.67× | 1,635.54× |
| All Properties across six pod counts | 270.59× | 1,442.10× |
| Configuration-level range | 52.66×–761.20× | 232.42×–14,903.88× |

Each tool's times are medians with inclusive quartiles. Configuration-level
speedups are medians of the ten matched DyNetiKAT-to-Lean ratios. Overall
speedups are geometric means with equal configuration weights. The
[supplementary table](DYNETIKAT_V11_CAMPAIGN_D_SUPPLEMENT.csv) reports
arithmetic means and sample standard deviations in seconds.

End-to-end is elapsed time from raw-input launch through exit. Checking
starts after loading and preparation and ends at the final verdict. Shared
preparation is measured once per pod count, repetition, and tool. The four
checking workloads reuse that state, and All Properties returns nine
verdicts in one batch. Loading is recorded separately in the ledger.

The manifest records an Intel Core i5-8500, Ubuntu 26.04.1 LTS, CPU affinity
0–5, Python 3.14.7, and NumPy 2.5.5. These are six-CPU measurements.
Campaign C has separate reproduction results and uses arithmetic ten-run
means.

The archive on the benchmark host is `/home/ali/.cache/dynetkat-bench/six-cpu-f61c8c0/campaign-D/main-modern`.
The original ledger and manifest contain absolute paths. For a relocated
archive, map the recorded archive, checkout, and executable roots to the
corresponding local roots and verify the files against the original hashes.
Keep the archived records and full logs intact.

| Archive file | SHA-256 |
|---|---|
| `attempts.jsonl` | `2b4fa69d843f5d5d7c39c3b39579035844657111ea2e2c41f8e19656a577572f` |
| `manifest.json` | `a79f37cf744a640ed625527880bc107cdca7109e47b866d4039a2c05e0c43615` |
| `summary.md` | `0cea6f23c44d29aafdcd47626567d5fe0ce727739b91a22ad1193a9c0fcb262a` |

## Results

Seconds as median [Q1, Q3]. Speedups are medians of matched ratios.

| Pods | Group | Raw pairs | Lean raw | DyNetiKAT raw | Raw speedup | Checking pairs | Lean check | DyNetiKAT check | Checking speedup |
|---|---|---|---|---|---|---|---|---|---|
| 6 | reachability_1 | 10/10 | 0.098 [0.097, 0.098] | 5.663 [5.653, 5.691] | 57.99× | 10/10 | 0.005 [0.005, 0.005] | 1.499 [1.493, 1.503] | 294.99× |
| 6 | reachability_2 | 10/10 | 0.094 [0.094, 0.094] | 5.669 [5.653, 5.682] | 60.45× | 10/10 | 0.001 [0.001, 0.001] | 1.497 [1.494, 1.500] | 1356.89× |
| 6 | waypointing | 10/10 | 0.097 [0.096, 0.097] | 5.103 [5.097, 5.107] | 52.66× | 10/10 | 0.004 [0.004, 0.004] | 0.923 [0.921, 0.925] | 232.42× |
| 6 | all_properties | 10/10 | 0.104 [0.103, 0.104] | 8.072 [8.062, 8.084] | 77.77× | 10/10 | 0.010 [0.010, 0.010] | 3.899 [3.896, 3.906] | 392.91× |
| 8 | reachability_1 | 10/10 | 0.180 [0.177, 0.180] | 17.172 [17.123, 17.219] | 95.95× | 10/10 | 0.009 [0.009, 0.009] | 4.212 [4.207, 4.219] | 451.94× |
| 8 | reachability_2 | 10/10 | 0.172 [0.171, 0.174] | 17.203 [17.175, 17.213] | 99.92× | 10/10 | 0.002 [0.002, 0.002] | 4.221 [4.211, 4.226] | 2211.36× |
| 8 | waypointing | 10/10 | 0.176 [0.175, 0.179] | 15.965 [15.937, 16.006] | 90.51× | 10/10 | 0.007 [0.007, 0.007] | 3.001 [2.995, 3.006] | 421.19× |
| 8 | all_properties | 10/10 | 0.187 [0.186, 0.189] | 24.354 [24.324, 24.387] | 129.99× | 10/10 | 0.018 [0.018, 0.018] | 11.406 [11.394, 11.426] | 632.17× |
| 10 | reachability_1 | 10/10 | 0.327 [0.326, 0.331] | 62.705 [62.604, 62.782] | 191.45× | 10/10 | 0.016 [0.016, 0.016] | 15.095 [15.064, 15.112] | 949.30× |
| 10 | reachability_2 | 10/10 | 0.314 [0.313, 0.314] | 62.750 [62.627, 62.846] | 200.00× | 10/10 | 0.003 [0.003, 0.003] | 15.068 [15.044, 15.097] | 4699.40× |
| 10 | waypointing | 10/10 | 0.322 [0.320, 0.324] | 57.538 [57.426, 57.755] | 178.51× | 10/10 | 0.012 [0.012, 0.012] | 9.860 [9.842, 9.871] | 816.54× |
| 10 | all_properties | 10/10 | 0.343 [0.342, 0.345] | 87.793 [87.597, 87.861] | 255.77× | 10/10 | 0.031 [0.030, 0.031] | 39.963 [39.912, 40.056] | 1306.28× |
| 12 | reachability_1 | 10/10 | 0.555 [0.553, 0.556] | 154.746 [154.530, 155.108] | 278.85× | 10/10 | 0.025 [0.025, 0.025] | 35.949 [35.862, 36.011] | 1457.87× |
| 12 | reachability_2 | 10/10 | 0.537 [0.537, 0.539] | 154.882 [154.596, 155.100] | 287.61× | 10/10 | 0.005 [0.005, 0.005] | 35.951 [35.922, 36.014] | 7184.50× |
| 12 | waypointing | 10/10 | 0.552 [0.551, 0.553] | 144.295 [144.052, 144.488] | 261.53× | 10/10 | 0.019 [0.019, 0.019] | 25.487 [25.436, 25.611] | 1352.57× |
| 12 | all_properties | 10/10 | 0.583 [0.580, 0.583] | 216.301 [215.882, 216.501] | 371.81× | 10/10 | 0.048 [0.048, 0.048] | 97.327 [97.292, 97.509] | 2034.59× |
| 14 | reachability_1 | 10/10 | 0.876 [0.873, 0.880] | 349.740 [349.138, 350.457] | 398.81× | 10/10 | 0.037 [0.037, 0.037] | 82.650 [82.424, 82.747] | 2241.17× |
| 14 | reachability_2 | 10/10 | 0.847 [0.847, 0.848] | 349.205 [348.800, 349.675] | 412.21× | 10/10 | 0.008 [0.007, 0.008] | 82.546 [82.390, 82.662] | 11007.10× |
| 14 | waypointing | 10/10 | 0.865 [0.863, 0.868] | 326.168 [325.799, 326.604] | 376.88× | 10/10 | 0.028 [0.028, 0.028] | 59.121 [59.026, 59.201] | 2101.43× |
| 14 | all_properties | 10/10 | 0.914 [0.912, 0.918] | 490.134 [489.990, 491.904] | 536.40× | 10/10 | 0.072 [0.071, 0.072] | 224.162 [223.866, 224.658] | 3130.61× |
| 16 | reachability_1 | 10/10 | 1.299 [1.296, 1.304] | 740.375 [739.556, 741.962] | 569.92× | 10/10 | 0.053 [0.052, 0.053] | 164.073 [163.589, 164.205] | 3121.59× |
| 16 | reachability_2 | 10/10 | 1.256 [1.254, 1.260] | 741.567 [739.606, 744.585] | 590.18× | 10/10 | 0.011 [0.011, 0.011] | 163.674 [163.370, 164.069] | 14903.88× |
| 16 | waypointing | 10/10 | 1.283 [1.278, 1.290] | 701.557 [700.063, 701.734] | 545.73× | 10/10 | 0.040 [0.040, 0.040] | 123.822 [123.736, 124.132] | 3061.83× |
| 16 | all_properties | 10/10 | 1.353 [1.351, 1.356] | 1028.957 [1027.054, 1030.295] | 761.20× | 10/10 | 0.104 [0.104, 0.104] | 451.505 [450.701, 453.011] | 4352.09× |

## Shared preparation

| Pods | Pairs | Lean | DyNetiKAT |
|---|---|---|---|
| 6 | 10/10 | 0.000 [0.000, 0.000] | 3.942 [3.938, 3.949] |
| 8 | 10/10 | 0.000 [0.000, 0.000] | 12.645 [12.618, 12.668] |
| 10 | 10/10 | 0.000 [0.000, 0.000] | 47.354 [47.236, 47.423] |
| 12 | 10/10 | 0.000 [0.000, 0.000] | 118.479 [118.264, 118.548] |
| 14 | 10/10 | 0.000 [0.000, 0.000] | 266.685 [266.529, 267.326] |
| 16 | 10/10 | 0.000 [0.000, 0.000] | 577.154 [575.603, 577.668] |

Raw geometric mean speedup: 215.67×

In `attempts.jsonl`, use pod count, group, timing mode, and repetition to
find each observation. The record gives its raw log directory and checksums.
