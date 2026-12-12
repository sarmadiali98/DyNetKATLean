# Single-run, no-deadline grid observations

These are the four gate observations used in the presentation: one fresh
process per engine for each equivalent 6×6 and 8×8 grid query. Both engines
returned true, matching the generator’s finite-relation oracle. CPU 2 was
pinned and process deadlines were disabled. This is a selected extract of
an unfinished larger campaign, not a completed repeated experiment. The
original campaign manifest is preserved as source-manifest.json; its blocks
and warmup settings describe the planned campaign, not these four samples.

| Grid | Lean wall / API (s) | KATch wall / API (s) | KATch wall / API speedup |
|---|---:|---:|---:|
| 6×6 | 44.4224 / 44.3733 | 0.694642 / 0.388695 | 64× / 114× |
| 8×8 | 835.4386 / 835.3998 | 1.017534 / 0.658216 | 821× / 1269× |

Speedup is Lean time divided by KATch time. API includes compilation and
checking after parsing; wall includes process startup through exit. See
../../README.md for the workload and adapters. No uncertainty or general
scalability inference is supported by one observation per tool and grid.
