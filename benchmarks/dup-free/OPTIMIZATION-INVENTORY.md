# KATch optimization inventory for the dup-free comparison

This inventory groups the pinned implementation into algorithm families.
KATch has no published count. Individual branches and memo tables can be
counted more finely. At this granularity there are 20 families: 14 with
verified Lean counterparts, three partial, and three outside the corpus.

Reference sources at [the pinned KATch revision](https://github.com/cornell-netlab/KATch/tree/c47e7419c5b78f48361faeeaadfbe56b430eb224)
include [SPP.scala](https://github.com/cornell-netlab/KATch/blob/c47e7419c5b78f48361faeeaadfbe56b430eb224/src/main/scala/SPP.scala)
and [Bisim.scala](https://github.com/cornell-netlab/KATch/blob/c47e7419c5b78f48361faeeaadfbe56b430eb224/src/main/scala/Bisim.scala).
Lean implementation and proof statements are in
[SPP.lean](../../packages/NetKATLean/NetKATLean/Core/SPP.lean) and
[SPPTheory.lean](../../packages/NetKATLean/NetKATLean/Core/SPPTheory.lean).

| Family | Status in Lean | What it does |
|---|---|---|
| Field-level decision diagrams | Implemented | Represent packet relations as field nodes with output continuations. |
| Node interning | Implemented | Reuse structurally identical nodes and verify hash hits against actual keys. |
| Operation memoization | Implemented | Reuse diagram union and composition results within an arena. |
| Expression compilation memoization | Implemented | Compile repeated policy subterms once per arena. |
| Unchanged-field skipping | Implemented | Jump over a preserved prefix and compare or compose the suffix. |
| Compressed defaults | Implemented | Share constant, diagonal, and combined write/identity rows across ordinary inputs. |
| Indexed input exceptions | Implemented | Find sparse row overrides through a verified hash index. |
| Sparse input-key union | Implemented | Group live input rows and merge within their buckets. |
| Sparse output-key union | Implemented | Group constant writes by output and union their continuations. |
| Sparse composition | Implemented | Join feasible branches and accumulate products by output key. |
| Repeated squaring | Implemented | Compute reflexive-transitive closure using exact fixed points and a finite bound. |
| Balanced unions | Implemented | Merge subdiagrams in a balanced tree where bulk builders do not apply. |
| Symbolic images and preimages | Implemented | Compute exact forward and backward packet sets. |
| Restriction before propagation | Implemented | Seed the routed checker from endpoint tests. |
| End-to-end canonical identity equality | Partial | Lean has interning, closure IDs and exact semantic equality. Some equivalent diagrams still need semantic comparison. |
| Smart-constructor normalization throughout | Partial | Lean collapses common identity and zero cases and compresses defaults. Coverage varies by operation. |
| Dedicated packet-set engine | Partial | Lean uses certified SPP-encoded packet sets. KATch also has native SP operations and direct SP/SPP traversals. |
| Symbolic history derivatives | Outside this corpus | Support equivalence with packet histories. The frozen inputs are dup-free. |
| General SPP intersection and difference | Outside this corpus | Support richer relational syntax and derivative operations. |
| Standalone predicate quantifiers | Outside this corpus | Expose existential and universal projection on symbolic predicates. |

Implementing a sound optimization can still slow a workload by increasing
allocations or shifting work to equality checks. The artifact includes
changes with measured benefits and keeps the remaining partial families
as separate engineering work. Lean also has verified specializations
such as guard-aware direction selection, sparse set fixed points, and
binary products, which are outside this KATch-derived count.
