# DyNetKATLean contributor instructions

Read [PROGRESS.md](PROGRESS.md) for the active work and
[ARCHITECTURE.md](ARCHITECTURE.md) for the design and proof boundaries.
Use the nearest package instructions if present.

## Scope and conventions

- Lean is the semantic authority. Python, Scala and Java may parse benchmark
  inputs, invoke checkers, and collect or audit evidence. Keep that work outside
  the trusted semantics and proofs.
- Use the checked-in Lean 4.19.0 toolchains and Lake manifests. Preserve layer
  boundaries and standalone consumer builds. Keep full NetKAT opt-in through
  `import NetKATLean.Full` and keep the dup-free API and artifact separate.
- Preserve paper syntax, semantics, equations and per-packet consistency.
  Distinguish source-paper claims, implementation choices and extensions.
  The mathematical reference is arXiv:2102.10035v4. Historical tool parity
  targets DyNetiKAT v1.1. Record scope changes in the architecture or audit docs.
- Reuse existing verified operations. Prove semantic preservation in Lean for
  each checker optimization and preserve the relevant public correctness
  theorem. Use exact operations, with no approximation or arbitrary history
  cutoff. Justify termination from a finite carrier or another proved measure.
  Select execution strategies from the input or verified runtime state,
  independent of benchmark timings and expected verdicts.
- Do not introduce new axioms, `sorry`, or `admit` into accepted proofs.
  Keep executable checks separate from proof-only enumeration. State finite
  schema assumptions and distinguish theorem-backed correctness from
  benchmark agreement.
- Follow local naming and imports. Use UpperCamelCase for Lean types and
  constructors and lowerCamelCase for definitions and theorems. Use typed
  Python 3, snake_case and deterministic benchmark serialization. Tracked
  text is subject to `scripts/check-em-dashes.sh`.
- Check the working tree before editing. Preserve unrelated files and prior
  changes. Commit and push only when authorized. Use Git author and committer
  `Ali Sarmadi <sarmadiali98@gmail.com>` for authorized project commits.
  Keep identity settings scoped to this repository or invocation. Monitor
  GitHub Actions after an authorized push when release verification is in scope.

## Testing

Run the narrow relevant build and regressions before reporting a change.
Run the release checks before calling a release ready. Use the workspace's
Lake environment with explicit targets.

| Scope | Commands from repository root |
|---|---|
| Integration build and Python tests | `./scripts/verify.sh` |
| Full NetKAT checker and regressions | `(cd lean && lake build netkat-full-bench && lake env lean ../packages/NetKATLean/test_full_netkat.lean)` |
| Dup-free evidence audit | `python3 benchmarks/dup-free/audit_frozen.py` |
| Release verification and package consumers | `./scripts/verify-release.sh all` |
| CI parity | Build and run the targets in [Verify](.github/workflows/verify.yml) using the locked Docker images and offline verification commands. |

## Performance evidence

- Preserve the [frozen 384-case dup-free artifact](benchmarks/dup-free/FROZEN.md).
  Put revised workloads, input locks and results in a new directory. Keep the
  [20-case full-history suite](benchmarks/full/README.md) distinct from it.
- For comparable reruns, retain input hashes and expected verdicts, pin the
  KATch revision, run the engines sequentially on the same logical core, and
  warm one persistent JVM before measuring. Use CPU 4 for continuation of
  the recorded runs on this host. Record any host or protocol changes.
  Impose no wall-clock or CPU-time deadline on benchmark checks. Preserve
  the frozen artifact's documented memory settings when reproducing it.
- Use the suite-specific repetitions and warmups in its manifest or
  reproduction guide. Record parsing and checker time separately, preserve
  raw observations, medians and provenance, and validate each verdict.
  Use saved baselines for same-run comparisons when available. Report losses,
  regressions and workload limits alongside wins.
