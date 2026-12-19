# Continuation status

Snapshot as of December 19, 2026. Paper writing is on hold. Continue from
the checked-out files and this handoff.

## Worktree and release status

- The full-history release was pushed as `aa4e14b`. All four jobs in its
  Verify workflow passed. Fetch before checking the current remote state
  or preparing a push.
- The follow-up profiling evidence, guarded-ingress closure, early
  mismatch detection, shared control edges, keyed visited store,
  regressions, and paired results are local worktree changes. Preserve
  the unrelated untracked `tmp/` material.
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
| Symbolic outer checker | `Full.regionCheck` tries the single-SPP terminal-snapshot path first, including ingress-restricted closure for guarded silent stars in schemas with at most two fields. The region search chooses matrix or frontier closure per operand and checks final-packet agreement on each frontier before forcing successor partitions. `Full.regionCheck_eq_check` proves agreement with the reference. [Regions.lean](packages/NetKATLean/NetKATLean/Full/Regions.lean) |
| Latest full-history verification | The keyed-visited comparison recorded 700 expected verdicts over 20 cases and five engines. The [full regressions](packages/NetKATLean/test_full_netkat.lean) include guarded stars, revisited silent controls, mismatches before and after a snapshot, and mixed matrix/frontier closure. [Paired results](benchmarks/full/KEYED-VISITED.md) |

The latest run pinned logical CPU 4, warmed one KATch JVM with 150 checks
per case, and measured seven samples per engine and case with no timeout.
Against shared-control-edges in the same run, the cycle with its `dup`
removed improved from 0.517 ms to 0.491 ms. The new build had lower medians
on 12 of 20 cases, with a median candidate-to-baseline ratio of 98.5%. The
benchmark executable is `netkat-full-bench`, with modes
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

## Local follow-up release verification

The December 19 follow-up review covered the guarded-ingress, early
mismatch, shared-edge, and keyed-visited changes. The opt-in consumer
still resolves `Full.regionCheck_eq_check`. The full release script
passed on the host and in a network-disabled Docker integration image
rebuilt from the current source on the existing locked dependency
layers. Both runs passed the three package and consumer checks, all
15 integration Lean regression files, all 35 Python tests, and the
isolated package builds.

The evidence review regenerated all 20 input hashes, validated 4,760
suite verdicts and 1,008 targeted native verdicts, checked the medians,
and read 5,440 raw stacks. The frozen dup-free audit passed. The
follow-up remains local.

## Latest profile

The CPU 4 replay matched all 700 expected verdicts using the same
frontier-shared executable, saved adaptive executable, and warmed KATch
JVM. Both 16-step silent chains use the single-SPP terminal-snapshot path.
Five squarings of the full step relation account for 80 row joins per
chain before the result is restricted by the ingress test. In the
cycle with its `dup` removed, the largest sampled costs are residual-plan
construction and grouped silent exploration. The guarded-ingress change
addresses the chain bottleneck by reusing the certified `SPP.seqStar`
computation. Early mismatch detection reduces the cycle's three snapshot
partitions to zero and its six silent frontier queries to two in a
debugger run. [Baseline profile and raw stacks](benchmarks/full/SILENT-CHAIN-PROFILE.md) ·
[Cycle counters and comparison](benchmarks/full/EARLY-MISMATCH.md)

The follow-up CPU 4 profile found silent setup on 119 of 308 retained
checker stacks and silent frontier closure on 139 for the cycle without
`dup`. Final-packet comparison appeared on two. Both equivalent cycle
slowdowns reproduced in six paired native batches, with median paired
regressions of 6.4% and 4.2%. Star commutation was 4.3% slower by the
same measure. All three had identical closure, partition, and comparison
call counts in the two builds. [Follow-up profile and raw evidence](benchmarks/full/EARLY-MISMATCH-PROFILE.md)

Silent setup now shares labeled edges across instruction collection,
row compilation, and closure selection. Breakpoint runs on the cycle and
three equivalent cases recorded one extraction per prepared control
instead of three. The cycle without `dup` went from 33 setup calls to 11.
[Shared setup and paired results](benchmarks/full/SHARED-CONTROL-EDGES.md)

On the shared-edge binary, 150 of 301 retained stacks for the cycle
without `dup` were in silent frontier closure. Of those, successor
merging appeared on 43 and visited subtraction on 52. The equivalent
cycles had more merge than novelty samples, while star commutation had
more novelty than merge samples. The CPU 4 replay matched 560 verdicts
using the unchanged binary and warmed KATch.
[Frontier profile and raw evidence](benchmarks/full/SHARED-EDGES-FRONTIER-PROFILE.md)

## Open work and next steps

1. The local follow-up diff passed release verification. Stage and
   publish the intended files, and monitor GitHub Actions, when
   authorized.
2. If continuing performance work, profile the remaining successor
   composition and final-packet setup on the cycle without `dup`. It is
   still the largest measured loss to KATch, at 0.491 ms versus 0.106 ms.
   Local regressions cover the current correctness scope. The goal of
   matching KATch across this suite would still leave nine slower
   queries, and this workload has limited coverage of matrix closure.
3. Keep the full-history benchmark claims scoped to direct equivalence.
   The 20 cases combine upstream KATch examples and test assertions with
   local cases and one upstream/generated pair. Larger KATch NKPL workloads
   that use projection or `forward` have not been reproduced by this
   harness. Extending that comparison would require explicit support and
   a separately documented corpus.

No open semantic defect is recorded for the verified full equivalence
paths. Remaining work concerns release integration, benchmark coverage and
performance. No claim of full KATch query-language parity is established.
