# Continuation status

Snapshot as of December 17, 2026. Paper writing is on hold. Continue from
the checked-out files and this handoff.

## Worktree and release status

- Local `main` is at `23bf1a2` (verified dup-free release and frozen
  benchmark). The local `origin/main` tracking ref is at `2a8893e`.
  At handoff, local `main` is six commits ahead of that cached ref with
  no commits behind it. Fetch before making any claim about live GitHub
  state or preparing a push.
- Full-history checker, its regression changes, benchmark harness and full
  results are present in the worktree as tracked edits and untracked files.
  They need an intentional review and commit when authorized. The
  unrelated untracked `tmp/` material should be kept out of that commit.
- The frozen dup-free release covers 384 cases and 2,616 timed observations.
  All verdicts matched. Its recorded Lean win count is 258. Keep this as
  the dup-free baseline. [Frozen release](benchmarks/dup-free/FROZEN.md)

## Implemented and verified

| Area | Current status and entry point |
|---|---|
| Dup-free NetKAT | Verified SPP checking with sparse field decision diagrams, memoization, repeated squaring and adaptive forward/backward reachability. `SPP.check` and `SPP.check_correct` in [Core/SPP.lean](packages/NetKATLean/NetKATLean/Core/SPP.lean). The native algebraic API used by DyNetKAT remains separate. |
| Full history semantics | `Full.Program`, `dup`, history denotation and algebra are exported by [NetKATLean.Full](packages/NetKATLean/NetKATLean/Full.lean). [Trace.lean](packages/NetKATLean/NetKATLean/Full/Trace.lean) relates histories to emitted snapshots and a final packet. |
| Full reference checker | `Full.check` and `Full.check_correct` in [Automaton.lean](packages/NetKATLean/NetKATLean/Full/Automaton.lean). Exact finite-state search with unbounded finite histories, including `dup*`. |
| Hybrid checker | `Full.symbolicCheck` uses SPPs for silent closure and materializes its boundary for concrete outer search. `Full.symbolicCheck_eq_check` and `Full.symbolicCheck_embed` prove agreement with the reference and with `SPP.check` on embedded dup-free policies. [Symbolic.lean](packages/NetKATLean/NetKATLean/Full/Symbolic.lean) |
| Symbolic outer checker | `Full.regionCheck` uses symbolic input and snapshot regions. It tries the single-SPP terminal-snapshot path first, then selects matrix or frontier closure per operand from the silent control graph. The prepared frontier now shares the control list and finite bound across residual queries. `Full.regionCheck_eq_check` proves agreement with the reference. [Regions.lean](packages/NetKATLean/NetKATLean/Full/Regions.lean) |
| Latest full-history verification | The native benchmark build and [full regressions](packages/NetKATLean/test_full_netkat.lean) passed. Coverage includes snapshot order, input/snapshot correlation, overlapping continuations, unbounded `dup*`, finite approximations, embedded dup-free cases, the terminal snapshot shortcut, mixed matrix/frontier closure, and empty schema edge cases. The latest paired run recorded 700 expected verdicts over 20 cases and five engines. [Profile and evidence](benchmarks/full/FRONTIER-SETUP.md) |

The latest run pinned logical CPU 4, warmed one KATch JVM with 150 checks
per case, and measured seven samples per engine and case with no timeout.
The target `dup*` versus its 12-step approximation improved from 1.796 ms
to 0.948 ms, with KATch at 1.787 ms. The fix improved 18 of 20 cases
against the preceding adaptive build. Use the paired raw results for
comparisons. The benchmark executable is `netkat-full-bench`, with modes
`reference`, `symbolic` and `regions`. [Full benchmark guide](benchmarks/full/README.md)

## Full-history release verification

The release review made the CI coverage explicit. The NetKATLean package
verification builds `NetKATLean.Full` and runs `test_full_netkat.lean`.
The standalone consumer separately checks the opt-in import and
`regionCheck_eq_check`. The integration image builds `netkat-full-bench`.

Host release verification passed for all packages and consumers, the
integration Lean regressions, 35 Python tests, and the isolated package
builds. The native full-history executable matches the recorded baseline
hash. All 20 workload hashes and all 700 recorded verdicts matched the
manifest, and the per-case medians matched the raw observations. The
frozen dup-free evidence audit also passed.

All four CI targets passed locally with Docker networking disabled. The
clean image build stalled while fetching Debian indexes. The offline
verification reused the existing locked KATLean and Python dependency
layers and rebuilt the remaining targets from the current worktree.

## Open work and next steps

1. Profile the largest remaining losses using the
   [latest per-case medians](benchmarks/full/results/frontier-shared/summary.csv).
   For example, the 16-step silent chain took 1.348 ms in Lean versus
   0.603 ms in KATch. Keep any changes exact, prove them in Lean, and use
   paired reruns with the same workload. The 20-case suite used the
   single-SPP path on eight and frontier closure on twelve. Matrix
   selection has a separate regression and needs broader workload evidence
   if drawing performance conclusions about it.
2. Keep the full-history benchmark claims scoped to direct equivalence.
   The 20 cases combine upstream KATch examples and test assertions with
   local cases and one upstream/generated pair. Larger KATch NKPL workloads
   that use projection or `forward` have not been reproduced by this
   harness. Extending that comparison would require explicit support and
   a separately documented corpus.
3. Once the full-history release diff and evidence are ready, stage only
   intended files and commit or push when authorized. Keep the frozen
   dup-free corpus intact. Resume paper writing only when requested.

No open semantic defect is recorded for the verified full equivalence
paths. Remaining work concerns release integration, benchmark coverage and
performance. No claim of full KATch query-language parity is established.
