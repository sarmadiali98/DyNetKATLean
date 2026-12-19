# Architecture and decisions

## Layers and entry points

- **KATLean** provides the abstract Kleene algebra with tests interface and
  Boolean tests. `KATLean.Native` adds guarded-language syntax, symbolic
  partial derivatives and a verified equivalence decision over KAT.
- **NetKATLean** instantiates the packet model, history semantics, packet
  axioms and symbolic checking. The dup-free algebraic pipeline exposes
  `netkatEquiv` and `netkatIsZero` to DyNetKAT. The independent verified
  `SPP.check` is the accelerated dup-free benchmark engine.
- **DyNetKATLean** builds the admitted-program SOS, normalization,
  equational and certified analysis layers on NetKATLean. The
  [existing architecture reference](docs/ARCHITECTURE.md) details E_NK,
  E_DNK, graph tables and the historical compatibility surfaces. The
  integration CLI target is `dynetkat` in [lean/lakefile.toml](lean/lakefile.toml).
  **StacKATLean** is a separate stack-language package.

## Full NetKAT decisions

1. **Opt-in boundary.** `import NetKATLean.Full` exposes history-sensitive
   algebra and checking. Preserve the dup-free package and its released
   benchmark contract. The generic reference uses finite, potentially
   field-dependent schemas. The current SPP-backed engines use uniform
   finite fields `Fin d → Fin n`.
2. **Observable behavior.** A trace consists of snapshots in execution order
   and a final packet. `dup` emits the current packet, then execution
   continues with the same packet. Tests and writes are silent. The
   [trace theorem](packages/NetKATLean/NetKATLean/Full/Trace.lean) connects that
   model to nonempty packet-history denotation for an arbitrary existing
   history tail.
3. **Reference search.** The [instruction automaton](packages/NetKATLean/NetKATLean/Full/Automaton.lean)
   uses finite partial-derivative control. It closes silent transitions,
   follows observable snapshots, and compares the sets of final packets
   at reachable powerset pairs. The finite control and packet carriers
   bound saturation. There is no history-depth cutoff.
4. **Symbolic regions.** A [region obligation](packages/NetKATLean/NetKATLean/Full/Regions.lean)
   associates a residual-control pair with an SPP packet region. Search
   starts with the region for all inputs, subtracts packets already
   visited for each pair, and compares final-packet relations on that
   pair's region. Partition the joint input/snapshot relation by exact
   residual subsets *before* taking forward images. Projecting earlier
   could conflate snapshots from different inputs. The executable
   `regionCheck` uses diagrams at input and snapshot boundaries. Its
   concrete interpretation is used in proofs.
5. **Exact closure paths.** If both operands factor into a silent
   block followed by one terminal snapshot, compare their compiled SPPs
   directly. The [terminal-snapshot proof](packages/NetKATLean/NetKATLean/Full/TerminalSnapshot.lean)
   shows that the snapshot records the block's output. In schemas with at
   most two fields, a star following a trailing field equality or complete
   packet test uses `SPP.seqStar` to close the compiled ingress relation
   under the body while retaining each input's reachable outputs. Other
   stars in this compiler use `SPP.star`. For programs that require the
   outer region search, choose per operand using the syntactic silent
   graph. Select [matrix squaring](packages/NetKATLean/NetKATLean/Full/SilentSquare.lean)
   for an explicit self-loop where Boolean squaring introduces no new
   control pairs, counting identity edges implicitly. Select grouped
   frontier closure otherwise. The frontier keeps one accumulated SPP
   per visited control. Lean proves that lookup and merging preserve the
   decoded visited relation and finite saturation. The selection rule is
   conservative because packet guards may eliminate structural edges.
   It requires no timing data.
6. **Share invariant work.** Extract each control's labeled edges once
   per operand during silent setup. Instruction collection, graph-row
   compilation, and closure selection use those same certified rows. Prepare either the matrix
   closure or the frontier control list and bound once per operand.
   Reuse each residual pair's transition partition and
   final-packet relations in one plan. The successor partition is computed
   on demand and memoized. The
   [region search](packages/NetKATLean/NetKATLean/Full/RegionSearch.lean)
   uses equality-certified cache lookups and checks final-packet agreement
   on the current frontier before forcing its successors.
   `RegionSearch.checkCached_eq` equates this check with checking every
   obligation of the exhaustive region search.

The proof chain ends in `Full.regionCheck_eq_check` and
`Full.check_correct`. Verified relation intersection and left difference
live in [SPPRegions.lean](packages/NetKATLean/NetKATLean/Core/SPPRegions.lean).
The previous [hybrid symbolic checker](packages/NetKATLean/NetKATLean/Full/Symbolic.lean)
is retained as a separate comparison point.

## Evidence boundaries

The [dup-free artifact](benchmarks/dup-free/FROZEN.md) and
[full-history benchmark](benchmarks/full/README.md) have separate corpora,
KATch revisions and protocols. The full harness compares direct policy
equivalence with matched finite input guards. Its observations support
performance and verdict agreement on that workload. Lean theorems
establish checker correctness for the stated semantics. Keep timing
evidence, theorem claims and native NKPL feature coverage distinct.
