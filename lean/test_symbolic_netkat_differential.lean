import NetKATLean.Core.FieldDD
import DyNetKAT.NetKAT.Legacy
import NetKATLean.Core.SymbolicDerives
import DyNetKATLean.Core.SafetyCheck
import Lean.Util.FoldConsts

namespace SymbolicNetKATDifferential

open DyNetKAT.NetKAT

private def p : NetKAT := .assign1 .port .v8
private def q : NetKAT := .assign1 .port .v9
private def t : NetKAT := NetKAT.fieldTest .port .v8

private def corpus : List (NetKAT × NetKAT) :=
  [(.drop, .drop), (.drop, .id), (.drop, .test .pFalse), (.id, .test .pTrue),
   (p, q), (p, .id), (p, .union p p), (t, .id),
   (.seq p q, q), (.seq p q, p), (.seq t p, t), (.seq p t, p),
   (.seq q t, .drop), (.union .id p, .star p), (.star p, .star q),
   (.star (.star p), .star p), (.union t p, p), (.seq .id t, t)]

#eval do
  for ((a, b), i) in corpus.zipIdx do
    let expected := legacyNetkatEquiv a b
    unless netkatEquiv a b == expected do
      throw (IO.userError s!"symbolic/legacy disagreement at case {i}")
  IO.println s!"{corpus.length} symbolic/legacy comparisons passed"

example (h : netkatNativeEquiv (.seq p q) q = true) : Derives (.seq p q) q :=
  (netkatNativeEquiv_iff_derives _ _).mp h

example (h : netkatNativeEquiv p q = false) : ¬ Derives p q :=
  netkatNativeEquiv_false_not_derives h

open Lean in
private partial def proofDependencies (env : Environment) (pending : List Name)
    (seen : Std.HashSet Name := {}) : Std.HashSet Name :=
  match pending with
  | [] => seen
  | name :: rest =>
    if seen.contains name then proofDependencies env rest seen
    else
      let body := (env.find? name).bind ConstantInfo.value?
      let next := (body.map Lean.Expr.getUsedConstants).getD #[] |>.toList.filter fun n =>
        n.toString.startsWith "KATLean." || n.toString.startsWith "DyNetKAT." ||
        n.toString.startsWith "_private.KATLean." || n.toString.startsWith "_private.DyNetKAT." ||
        n.toString.startsWith "_private.NetKATLean." || n.toString.startsWith "_private.DyNetKATLean."
      proofDependencies env (next ++ rest) (seen.insert name)

open Lean in
run_cmd do
  let env ← getEnv
  let used := proofDependencies env [``netkatNativeEquiv_iff_derives, ``netkatEquiv_correct,
    ``netkatIsZero, `DyNetKAT.DyNetKAT.netkatExistsNonempty]
  for n in [``derives_of_equiv_starFree, ``exists_derives_starFree_symbolic,
      ``KATLean.NetKAT.Symbolic.Schema.star_induction, ``Derives.paMatchAllFor, ``Derives.lfpR] do
    unless used.contains n do throwError "expected derivation dependency: {n}"
  for n in used do
    if [``legacyNetkatEquiv, ``netkatEquivAt, ``execute,
        ``packetList, ``normalize, ``normalize_derives, ``boundedPolicy,
        ``ctxPkt_card, `DyNetKAT.NetKAT.instFintypeCtxPkt,
        `KATLean.Native.Explicit.decideLanguageEquiv].contains n ||
        n.toString.endsWith ".enumerateFields" ||
        n.toString.startsWith "DyNetKAT.NetKAT.KATch" then
      throwError "exhaustive or experimental dependency: {n}"

#print axioms netkatEquiv_correct
#print axioms netkatIsZero_correct
#print axioms derives_of_equiv_starFree
#print axioms exists_derives_starFree_symbolic
#print axioms netkatNativeEquiv_iff_derives
#print axioms netkatNativeEquiv_false_not_derives

-- Exercise the compiled test/star specialization in a two-field schema.
-- The second field must survive every iteration.
private abbrev tiny := PacketSchema.ofFields (Fin 2) (fun _ => Fin 3)
private def atNode (i : Fin 3) : NetKAT tiny := .fieldTestFor (0 : Fin 2) i
private def putNode (i : Fin 3) : NetKAT tiny := .assign1 (0 : Fin 2) i
private def hop (i j : Fin 3) : NetKAT tiny := .seq (atNode i) (putNode j)

#eval do
  let cycle := NetKAT.union (hop 0 1) (hop 1 0)
  let loop := NetKAT.star cycle
  let start := atNode 0
  let queries : List (NetKAT tiny × NetKAT tiny × Bool) := [
    (.seq start loop, .union start (hop 0 1), true),
    (.seq start loop, hop 0 1, false),
    (.seq (atNode 2) loop, atNode 2, true),
    (.seq (.test .pFalse) loop, .drop, true),
    (.seq (.test .pTrue) loop, loop, true),
    (.seq start (.star (.star cycle)), .seq start loop, true),
    (.seq start loop, .seq (.seq start loop) (.assign1 (1 : Fin 2) (0 : Fin 3)), false)]
  for ((a, b, expected), i) in queries.zipIdx do
    unless FieldDD.check (d := 2) (n := 3) a b == expected do
      throw (IO.userError s!"field diagram star disagreement at case {i}")
    unless netkatNativeEquivFinite a b == expected do
      throw (IO.userError s!"restricted star disagreement at case {i}")
  IO.println s!"{queries.length} restricted star comparisons passed"

#print axioms netkatNativeEquiv_shared
#print axioms KATLean.NetKAT.Symbolic.Schema.reach_correct
#print axioms KATLean.NetKAT.Guard.product_correct

-- Repeating a composite operation in the same arena must reuse its result.
#eval do
  let path := NetKAT.union (hop 0 1) (hop 1 2)
  let packet : FieldDD.Pkt 2 3 := fun _ => 0
  let ops : List (NetKAT tiny) := [
    path, .seq path path, .star path, .seq (atNode 0) (.star path)]
  for term in ops do
    let first := FieldDD.compile (d := 2) (n := 3) term {}
    let second := FieldDD.compile (d := 2) (n := 3) term first.2
    unless second.2.hits > first.2.hits && second.2.nodes.size == first.2.nodes.size &&
        second.2.results.size == first.2.results.size && first.1 == second.1 do
      throw (IO.userError "field diagram cache failed to reuse a result")
  let queries : List (NetKAT tiny × NetKAT tiny × Bool) := [
    (.seq (atNode 0) (.star path), .union (atNode 0) (.union (hop 0 1) (hop 0 2)), true),
    (.union (putNode 0) (putNode 1), .union (putNode 1) (putNode 0), true),
    (.completeTest packet, .seq (atNode 0) (.fieldTestFor (1 : Fin 2) (0 : Fin 3)), true),
    (.test (.pNot .pFalse), .id, true),
    (.seq (putNode 1) (atNode 0), .drop, true),
    (.star path, path, false)]
  for ((a,b,expected), i) in queries.zipIdx do
    unless FieldDD.check (d := 2) (n := 3) a b == expected do
      throw (IO.userError s!"field diagram disagreement at case {i}")
  IO.println "Field diagram cache and semantics checks passed"

#print axioms FieldDD.intern_correct
#print axioms FieldDD.intern_present
#print axioms FieldDD.cached_repeat
#print axioms FieldDD.cached_correct
#print axioms FieldDD.compile_correct
#print axioms FieldDD.check_eq


#print axioms FieldDD.certified_sound

-- A pair of correlated writes cannot be replaced by independent choices.
#eval do
  let other : Fin 3 → NetKAT tiny := fun v => .assign1 (1 : Fin 2) v
  let first := (putNode 0).union (putNode 1)
  let second := (other 0).union (other 1)
  let independent := first.seq second
  let correlated := ((putNode 0).seq (other 0)).union ((putNode 1).seq (other 1))
  let cert := FieldDD.certified (d := 2) (n := 3)
  let check := FieldDD.check (d := 2) (n := 3)
  unless cert (independent.seq independent) independent &&
      cert ((putNode 2).seq independent) independent &&
      cert (second.seq first) independent do
    throw (IO.userError "independent write certificate missing")
  unless !cert correlated independent && !check correlated independent &&
      !check first independent && !check ((putNode 0).seq (putNode 1)) (putNode 0) &&
      check first ((putNode 1).union (putNode 0)) do
    throw (IO.userError "incorrect write comparison or fallback")
  IO.println "Independent write and correlation checks passed"

end SymbolicNetKATDifferential
