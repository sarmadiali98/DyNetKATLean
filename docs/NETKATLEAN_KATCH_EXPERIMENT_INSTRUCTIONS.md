# NetKATLean–KATch experiment instructions

Prepared for Emilia. Scope: **only dup-free NetKATLean**, not the generic KAT checker or DyNetKAT process/reconfiguration analysis.

## 1. Project background and experimental goal

The repository has three layers:

- **KATLean** supplies generic Kleene algebra with tests: choice, sequence, star (finite repetition), Boolean guards, algebraic proofs, and a generic equivalence checker.
- **NetKATLean** supplies packet fields, tests, writes, and packet-policy semantics. Its dup-free checker compiles policies into symbolic relations of possible input/output packets. Choice becomes union, sequence becomes relational composition, and star becomes reflexive-transitive closure. It uses KATLean's shared Boolean machinery to compare compiled relations. Lean proofs connect the result to semantic equality and derivability in the NetKAT equation system. This specialized packet path is distinct from KATLean's generic derivative search.
- **DyNetKATLean** adds dynamic network processes and reconfiguration above the packet layer. Process reasoning can reuse NetKATLean equivalence and emptiness checks.

We want a reusable, formally verified base for future NetKAT extensions. This experiment evaluates **NetKATLean's executable dup-free equivalence interface** against KATch on the same supported queries.

`dup` records intermediate packets in histories. It is excluded here: we compare possible final outputs for each input, not complete histories. Full-history code elsewhere in the repository does not expand this experiment's scope.

Work in two stages:

1. Reproduce the existing custom shared corpus to validate setup.
2. Translate suitable queries from KATch's own published evaluation into the shared dup-free fragment and compare both engines.

The existing topology cases reuse KATch topology data but do **not** reproduce the paper's routing queries. Stage 2 requires new translation work; there is no existing NKPL-to-NetKATLean importer.

## 2. Fixed source versions

- DyNetKATLean: `a26d504cd126a5be9124e8c7ac7dd78dc9e0ae3e`
- KATch: `c47e7419c5b78f48361faeeaadfbe56b430eb224`
- Lean: `4.19.0` (selected by the repository)
- KATch's project selects sbt `1.9.6` and Scala `3.3.1`.

Use the same host for both engines. The harness allows a 4 GB JVM heap; additional memory and disk space are needed for builds. First builds download dependencies. Commands assume Bash; on macOS enter `bash` first if using another shell. Keep the same terminal open so the exported paths persist.

## 3A. Ubuntu setup

```bash
sudo apt-get update
sudo apt-get install -y \
  git curl ca-certificates gnupg build-essential \
  openjdk-17-jdk python3 python3-venv util-linux graphviz

sudo install -d -m 0755 /etc/apt/keyrings
curl -fsSL \
  'https://keyserver.ubuntu.com/pks/lookup?op=get&search=0x2EE0EA64E40A89B84B2DF73499E82A75642AC823' \
  | sudo gpg --dearmor -o /etc/apt/keyrings/scalasbt.gpg
echo 'deb [signed-by=/etc/apt/keyrings/scalasbt.gpg] https://repo.scala-sbt.org/scalasbt/debian all main' \
  | sudo tee /etc/apt/sources.list.d/sbt.list
sudo apt-get update
sudo apt-get install -y sbt
```

If that key file already exists, use the existing sbt installation or follow the official installation guide rather than overwriting it blindly.

## 3B. macOS setup (Intel or Apple Silicon)

Install Apple's command-line tools if they are not installed:

```bash
xcode-select --install
```

Complete the installer before continuing. Install Homebrew from <https://brew.sh> if needed, and follow its printed instructions to add `brew` to your PATH. Then:

```bash
brew install git python sbt openjdk@17 graphviz
export JAVA_HOME="$(brew --prefix openjdk@17)/libexec/openjdk.jdk/Contents/Home"
export PATH="$JAVA_HOME/bin:$PATH"
java -version
```

On Apple Silicon, use a native terminal and native Homebrew/JDK/Lean consistently. Record the architecture with `uname -m`.

The checked-in timing harness is Linux-specific (`taskset`, `lscpu`, and `/sys`). Section 6B provides a local macOS adaptation. It runs both tools without CPU affinity. Do not describe native macOS runs as CPU-pinned or combine their absolute times with the Linux campaign. The macOS adaptation has not been executed on a Mac by the author of these instructions.

## 4. Install Lean and build NetKATLean (both platforms)

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y
source "$HOME/.elan/env"

mkdir -p "$HOME/netkat-comparison"
cd "$HOME/netkat-comparison"
git clone https://github.com/sarmadiali98/DyNetKATLean.git
cd DyNetKATLean
git checkout --detach a26d504cd126a5be9124e8c7ac7dd78dc9e0ae3e
export DNK_REPO="$PWD"

cd "$DNK_REPO/lean"
lake exe cache get
lake build netkat-dup-free-bench
lean --version
test -x .lake/build/bin/netkat-dup-free-bench
```

`lake` is Lean's build tool; the cache command obtains precompiled mathematical dependencies. Build from `lean/`, not from an individual package directory.

## 5. Build KATch with the shared-input adapter (both platforms)

```bash
cd "$HOME/netkat-comparison"
git clone https://github.com/cornell-netlab/KATch.git
export KATCH_REPO="$PWD/KATch"
git -C "$KATCH_REPO" checkout --detach \
  c47e7419c5b78f48361faeeaadfbe56b430eb224

cd "$KATCH_REPO"
sbt -batch \
  "set Compile / unmanagedSources += file(\"$DNK_REPO/benchmarks/dup-free/KatchBenchmark.scala\")" \
  assembly

export KATCH_JAR="$KATCH_REPO/target/scala-3.3.1/KATch-assembly-0.1.0-SNAPSHOT.jar"
test -f "$KATCH_JAR"
```

The adapter calls upstream `Bisim.bisim`. It adds a source to this build without changing tracked KATch files. The harness rejects a different KATch revision or tracked modifications.

Prepare Python:

```bash
cd "$DNK_REPO"
python3 -m venv .venv-bench
source .venv-bench/bin/activate
python -m pip install matplotlib
```

## 6A. Run the existing corpus on Ubuntu

Choose an allowed logical CPU automatically:

```bash
export BENCH_CPU="$(python3 -c 'import os; print(min(os.sched_getaffinity(0)))')"
export BENCH_OUT="$HOME/netkat-comparison/results-reproduction-linux"
cd "$DNK_REPO"
python3 benchmarks/dup-free/run.py "$BENCH_OUT" \
  --katch-source "$KATCH_REPO" \
  --jar "$KATCH_JAR" \
  --cpu "$BENCH_CPU"
```

The output directory must not already exist. Keep the machine otherwise idle. This uses one pinned CPU for both engines, serially.

If the harness fails reading `scaling_governor` on a VM or a Linux host without CPU-frequency metadata, contact Ali with the traceback. That field is metadata, but any adaptation must be recorded.

## 6B. Run the existing corpus on macOS

Create a local copy of the harness in the **same directory** so its repository-relative paths remain valid. The following script checks the expected source snippets before changing them:

```bash
cd "$DNK_REPO"
python3 - <<'PY'
from pathlib import Path
src = Path('benchmarks/dup-free/run.py')
s = src.read_text()
changes = [
    ('cpu = ["taskset", "-c", str(args.cpu)]', 'cpu = []'),
    ('lscpu=capture(["lscpu"]), governor=pathlib.Path(\n'
     '            f"/sys/devices/system/cpu/cpu{args.cpu}/cpufreq/scaling_governor").read_text().strip(),',
     'lscpu=capture(["sysctl", "-a"]), governor="not applicable: macOS; CPU affinity not set",'),
]
for old, new in changes:
    if s.count(old) != 1:
        raise SystemExit('Source differs from the pinned revision; contact Ali before adapting it.')
    s = s.replace(old, new)
s = s.replace('"Generate an independently checked dup-free corpus and time both APIs."',
              '"Native macOS adaptation: unpinned shared-corpus timings."')
Path('benchmarks/dup-free/run_macos.py').write_text(s)
PY

export BENCH_OUT="$HOME/netkat-comparison/results-reproduction-macos"
python3 benchmarks/dup-free/run_macos.py "$BENCH_OUT" \
  --katch-source "$KATCH_REPO" \
  --jar "$KATCH_JAR" \
  --cpu 0
```

`--cpu 0` is only a required placeholder in this adaptation: **it does not pin execution to CPU 0**. The manifest's command lines omit `taskset`, and its governor field records the unpinned platform. Retain `run_macos.py` with the results. On Apple Silicon, OS scheduling may choose different core classes; report that limitation. Avoid sleep and concurrent heavy work during measurements.

## 7. Validate, plot, and archive results (both platforms)

After the run completes:

```bash
cd "$DNK_REPO"
python3 benchmarks/dup-free/audit.py "$BENCH_OUT"
python3 benchmarks/dup-free/plot.py \
  "$BENCH_OUT/summary.csv" "$BENCH_OUT/fresh-process.svg"
python3 benchmarks/dup-free/plot.py \
  "$BENCH_OUT/summary.csv" "$BENCH_OUT/warmed-api.svg" --warm
```

The existing corpus has 32 queries: chains, grids, independent field writes, and topology reachability. A query compares two policies; it does not execute a network simulation. Both tools receive identical serialized policy pairs. The generator validates expected verdicts with an independent finite-relation oracle using Warshall closure.

Defaults: five fresh-process repetitions per tool and query, five-second process deadlines, plus warmed measurements for eligible small cases. API time starts after AST parsing and includes compilation/checking. Process wall time includes startup through exit. Report both separately, together with completion counts and timeouts.

For a separate no-deadline campaign, choose a fresh output directory and add `--no-deadline` to the appropriate platform's run command. This removes process deadlines for both fresh and warmed modes; it does not reduce repetitions. Large Lean cases may take much longer.

Keep the complete output directory:

| Path | Purpose |
|---|---|
| `manifest.json` | Versions, hashes, host information, commands, and configuration |
| `inputs/` | Exact policy pairs |
| `raw.csv` | Individual timings, statuses, and verdicts |
| `summary.csv` | Aggregated results |
| `logs/` | Per-process output and errors |

Also record physical memory, CPU/model, OS version, power mode, and whether the machine was otherwise idle. On macOS, save `system_profiler SPHardwareDataType` and `sw_vers` output after removing personal identifiers such as hardware serial numbers before sharing.

## 8. Locate KATch's published benchmarks

In the pinned KATch checkout:

```text
nkpl/tutorial.nkpl
nkpl/fig09/
nkpl/fig10/
nkpl/fig10-less-cogentco/
nkpl/fig11/
```

NKPL is KATch's input language. Read the tutorial and upstream README, then begin with a small selection of actual evaluation queries. Upstream experiment scripts run KATch's evaluation; they do not automatically run NetKATLean.

For each query, record its original file, imports, parameters, property, expected verdict, supported operators, finite field domains, and the justification for its translation. Preserve the original query text or source hash. List excluded history-sensitive queries and their reasons.

## 9. Translate only the supported dup-free queries

Create a branch in our repository:

```bash
cd "$DNK_REPO"
git switch -c experiments/katch-published-dup-free
```

Implementation locations:

- `benchmarks/dup-free/run.py`: corpus generation, independent oracle, timing.
- `benchmarks/dup-free/KatchBenchmark.scala`: common-format reader for KATch.
- `lean/DyNetKAT/BenchmarkDupFree.lean`: common-format reader and NetKATLean entry point (`netkatNativeEquivFinite`).

Each input has four lines:

```text
number_of_fields
number_of_values_per_field
left_policy_in_postfix_notation
right_policy_in_postfix_notation
```

Supported tokens:

| Token | Meaning |
|---|---|
| `zero` | Drop: no outputs |
| `one` | Identity: preserve the packet |
| `test:FIELD:VALUE` | Field equality test |
| `not:FIELD:VALUE` | Negated field equality test |
| `set:FIELD:VALUE` | Field assignment |
| `union` | Binary choice |
| `seq` | Binary sequencing |
| `star` | Finite repetition, including zero iterations |

Indices start at zero. Example: two writes versus the final write alone:

```text
1
3
set:0:1 set:0:2 seq
set:0:2
```

Extend `declared_cases()` to generate translated cases. The existing generator adds shared input-domain restrictions and checks answers independently. Its case generator expects a reference policy, an equivalent variant, and an inequivalent variant; do not invent a variant without validating it. If an original benchmark supplies only one query, adapt the case-generation interface explicitly and update the audit consistently rather than mislabeling a synthetic counterpart as a published query. On macOS, regenerate `run_macos.py` after editing `run.py`.

Important semantic requirements:

- Do not mechanically delete `dup`. A history-dependent query is excluded unless a semantics-preserving reduction is justified.
- Map field names/values consistently and document the finite domains. KATch's broader value universe must be restricted to exactly the admitted question; updates must preserve that domain.
- The current adapter supports equality/inequality of a field to a constant, not arbitrary NKPL operators or arbitrary predicate negation as an input token. Any lowering must be justified.
- Reachability can become `A · H* · B ≡ 0`: a false equivalence verdict means an execution exists. A and B are ingress/destination tests. Keep existential reachability distinct from universal delivery properties.
- Use the independent oracle where tractable. If its explicit finite-state enumeration becomes infeasible, document that and establish another correctness check before timing; do not silently remove validation.

## 10. Requested deliverables

1. Translation code and a table mapping published KATch queries to shared policy pairs.
2. Excluded queries and scope reasons.
3. Complete raw evidence, including the macOS adaptation if used.
4. Verdict agreement and any discrepancies.
5. API and wall timings, repetitions, completion counts, and timeouts.
6. Host/tool versions and experimental settings.

Keep the existing custom corpus separate from the newly translated published workloads, and Linux results separate from native macOS results. A successful run on a supported fragment establishes that comparison, not full KATch feature parity.

Ali is available by email for setup questions, translation questions, or unexpected results. Include the command, error/log, OS/architecture, and source revisions when asking about a failure.

## References

- [Our harness documentation](https://github.com/sarmadiali98/DyNetKATLean/blob/a26d504cd126a5be9124e8c7ac7dd78dc9e0ae3e/benchmarks/dup-free/README.md)
- [Existing results](https://github.com/sarmadiali98/DyNetKATLean/blob/a26d504cd126a5be9124e8c7ac7dd78dc9e0ae3e/benchmarks/dup-free/RESULTS.md)
- [No-deadline grid evidence](https://github.com/sarmadiali98/DyNetKATLean/tree/a26d504cd126a5be9124e8c7ac7dd78dc9e0ae3e/benchmarks/dup-free/results/no-deadline-grids)
- [Pinned KATch README](https://github.com/cornell-netlab/KATch/blob/c47e7419c5b78f48361faeeaadfbe56b430eb224/README.md)
- [Official Lean installation](https://lean-lang.org/install/manual/)
- [Official sbt installation](https://www.scala-sbt.org/download/)
- [sbt on macOS](https://www.scala-sbt.org/1.x/docs/Installing-sbt-on-Mac.html)
