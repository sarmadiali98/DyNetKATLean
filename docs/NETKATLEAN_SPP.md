# Verified finite-packet NetKAT checker

Import `NetKATLean.Core.SPPTheory` for the dup-free SPP checker and its
correctness theorems. The input type `SPP.Policy d n` uses `d` fields with
values in `Fin n`. `SPP.check p q` returns true exactly when the two
policies describe the same input/output packet relation.

```lean
import NetKATLean.Core.SPPTheory

open DyNetKAT.NetKAT

def p : SPP.Policy 1 4 := .assign1 (0 : Fin 1) (2 : Fin 4)

example : SPP.check (p.seq p) p = true := by decide

example : Derives (p.seq p) p :=
  (SPP.check_iff_derives _ _).mp (by decide)
```

`SPP.compile_correct` connects compilation to `Semantics`.
`SPP.plus_correct`, `SPP.times_correct`, and `SPP.star_correct`
give the relational meanings of the diagram operations.
`SPP.check_correct` gives semantic equivalence and
`SPP.check_iff_derives` connects it to the dup-free equational theory.
Hash lookups check actual keys. The proofs require no collision-free hash.

The general checker compiles policies in a shared arena. For supported
routing queries of the form `ingress · body* · target ≡ 0`, the guard-aware
probe selects a certified forward or backward checker. That checker
evaluates the full policy.

For an extension, use the semantic and derivation theorems as the
interface to the base language. A new constructor with richer semantics
requires an interpretation or a semantics-preserving translation before
it can use the dup-free SPP checker. For heterogeneous packet schemas
use the broader `netkatNativeEquiv` API.

See the [frozen comparison and reproduction instructions](../benchmarks/dup-free/FROZEN.md).
