import NetKATLean.Core.SPPTheory

open DyNetKAT.NetKAT

namespace SPPTests

#print axioms SPP.check_correct
#print axioms SPP.check_eq
#print axioms SPP.check_iff_derives
#print axioms SPP.intern_repeat
#print axioms SPP.memo_repeat
#print axioms SPP.compile_correct

private abbrev Tiny := SPP.Policy 1 2

private def edge (a b : Fin 2) : Tiny :=
  .seq (.fieldTestFor (0 : Fin 1) a) (.assign1 (0 : Fin 1) b)

private def relation (mask : Nat) : Tiny :=
  ((List.range 4).filter fun i => mask.testBit i).foldl
    (fun p i => .union p (edge (Fin.ofNat' 2 (i / 2)) (Fin.ofNat' 2 i))) .drop

-- Exhaust all binary relations on two states. Use the independent explicit
-- packet evaluator as oracle, also testing the non-factored implementation.
#eval do
  let mut count := 0
  for i in [:16] do
    for j in [:16] do
      let p := relation i
      let q := relation j
      for a in [p, p.star, p.union q, p.seq q, p.seq q.star, (p.union q).star] do
        let oracle := FieldDD.equiv (d := 1) (n := 2) a q
        unless SPP.compareDD a q == oracle && SPP.check a q == oracle do
          throw (IO.userError s!"SPP mismatch on masks {i}, {j}")
        count := count + 1
  IO.println s!"{count} SPP comparisons against finite tabulation passed"

private abbrev Pair := SPP.Policy 2 2
private def setA (v : Fin 2) : Pair := .assign1 (0 : Fin 2) v
private def setB (v : Fin 2) : Pair := .assign1 (1 : Fin 2) v

#eval do
  let both := ((setA 0).seq (setB 0)).union ((setA 1).seq (setB 1))
  let anyPair := ((setA 0).union (setA 1)).seq ((setB 0).union (setB 1))
  let a : Predicate (FieldDD.schema 2 2) := .pFieldEq ⟨(0 : Fin 2), (1 : Fin 2)⟩
  let b : Predicate (FieldDD.schema 2 2) := .pFieldEq ⟨(1 : Fin 2), (1 : Fin 2)⟩
  let diag : Pair := .test (.pOr (.pAnd a b) (.pAnd (.pNot a) (.pNot b)))
  let concrete : Pair := .completeTest (fun _ => (1 : Fin 2))
  let cases : List (Pair × Pair × Bool) :=
    [(both,anyPair,false), (both.seq diag,both,true), (anyPair.seq diag,both,true),
     (both.star.star,both.star,true), (.test (.pNot (.pOr a b)),.test (.pAnd (.pNot a) (.pNot b)),true),
     (concrete,.test (.pAnd a b),true), (.test .pFalse,.drop,true), (.test .pTrue,.id,true)]
  for (p,q,expected) in cases do
    unless SPP.compareDD p q == expected && SPP.check p q == expected do
      throw (IO.userError "correlation, closure or guard mismatch")
  -- Identical fingerprints with different rows cannot justify equality.
  let left : SPP.D 2 1 := .node 42 (fun i => .cons i (.leaf true) .nil)
  let right : SPP.D 2 1 := .node 42 (fun _ => .nil)
  let (_,s) := SPP.intern left {}
  let (other,_) := SPP.intern right s
  if SPP.same 1 left other.val then throw (IO.userError "hash collision")
  IO.println "SPP correlation, closure, guard and collision checks passed"


#print axioms SPP.overrides_lookup
#print axioms SPP.compact_correct
#print axioms SPP.liftField_correct
#print axioms SPP.skip_correct
#print axioms SPP.eval_widen
#print axioms SPP.preserve_op

private abbrev Wide := SPP.Policy 4 2
private def atThird (v : Fin 2) : Wide := .fieldTestFor (2 : Fin 4) v
private def changeThird (v : Fin 2) : Wide := .assign1 (2 : Fin 4) v

-- A test at field 2 should have one jump over two fields, the test, and a
-- single identity suffix. Check semantics against explicit tabulation too.
#eval do
  let t := (SPP.compile (atThird 1) {}).1.val
  let .skip _ target child := t
    | throw (IO.userError "missing prefix jump")
  let some f := (if h : target.val = 2 then some (SPP.view (h ▸ child)) else none)
    | throw (IO.userError "incorrect jump depth")
  let .cons _ .pass .nil := f 1
    | throw (IO.userError "missing identity suffix")
  let toggle := ((atThird 0).seq (changeThird 1)).union ((atThird 1).seq (changeThird 0))
  let first : Wide := .assign1 (0 : Fin 4) (1 : Fin 2)
  let last : Wide := .assign1 (3 : Fin 4) (1 : Fin 2)
  let queries : List (Wide × Wide × Bool) := [
    (toggle.seq toggle,.id,true), (toggle.star,.union .id toggle,true),
    (toggle.seq first,first.seq toggle,true), (last.seq toggle,toggle.seq last,true),
    (toggle.seq last,toggle,false), (first.seq toggle,toggle,false),
    ((atThird 0).union (atThird 1),.id,true),
    ((changeThird 0).seq (atThird 1),.drop,true)]
  for (p,q,want) in queries do
    unless SPP.compareDD p q == want && FieldDD.equiv (d:=4) (n:=2) p q == want do
      throw (IO.userError "field skip mismatch")
  IO.println "Prefix, suffix, mixed-field and star checks passed"

-- Both operands skip a long prefix, with different first active fields.
#eval do
  let later : SPP.Policy 128 2 := .assign1 (126 : Fin 128) (1 : Fin 2)
  let earlier : SPP.Policy 128 2 := .assign1 (100 : Fin 128) (0 : Fin 2)
  let a := (SPP.compile later {}).1.val
  let b := (SPP.compile earlier {}).1.val
  let some ⟨depth, _⟩ := SPP.sharedPrefix a b
    | throw (IO.userError "missing shared prefix jump")
  unless depth.val == 28 do
    throw (IO.userError "jump crossed the first active field")
  unless SPP.compareDD (earlier.seq later) (later.seq earlier) &&
      !(SPP.compareDD (earlier.seq later) earlier) do
    throw (IO.userError "long prefix composition mismatch")
  IO.println "Long prefixes with unequal jump depths passed"

-- The equality shortcut also handles a full identity and a jump with an
-- identity continuation, even though their constructors differ.
#eval do
  let whole : SPP.D 2 128 := .pass
  let remainder : SPP.D 2 3 := .pass
  let jump := SPP.widen 42 3 128 (by decide) remainder
  let rejecting := SPP.widen 42 3 128 (by decide) (SPP.zero (n := 2) 3)
  unless SPP.same 128 whole jump && !(SPP.same 128 whole rejecting) do
    throw (IO.userError "semantic equality across a long jump failed")
  IO.println "Semantic equality across long jumps passed"

-- The first row is deliberately exceptional. Exercise both constant and
-- identity defaults and compare every output continuation.
#eval do
  let yes : SPP.D 7 1 := .pass
  let diagonal : Fin 7 → SPP.Row 7 1 := fun i => .cons i yes .nil
  let constant : Fin 7 → SPP.Row 7 1 := fun _ => .cons 4 yes .nil
  for base in [diagonal,constant] do
    let f : Fin 7 → SPP.Row 7 1 := fun i =>
      if i = 0 then .nil else if i = 3 then .cons 2 yes (.cons 6 yes .nil) else base i
    let m := SPP.overrides f base (List.finRange 7)
    unless m.size == 2 do throw (IO.userError "expected two overrides")
    let g := (SPP.compact f).val
    for i in List.finRange 7 do
      for j in List.finRange 7 do
        unless SPP.same 1 (SPP.get j (g i)) (SPP.get j (f i)) do
          throw (IO.userError "compressed row lookup mismatch")
  IO.println "Constant and diagonal default exceptions passed"

-- At a terminal field there is no continuation graph to compress.
-- Also check empty field domains and the unique zero-field packet.
#eval do
  let term : Fin 4 → SPP.Row 4 0 :=
    fun i => if i = 1 then .nil else .cons i (.leaf true) .nil
  let out := (SPP.compact term).val
  for i in List.finRange 4 do
    for j in List.finRange 4 do
      unless SPP.same 0 (SPP.get j (out i)) (SPP.get j (term i)) do
        throw (IO.userError "terminal row mismatch")
  unless SPP.check (d:=1) (n:=0) .drop .id &&
      !(SPP.check (d:=0) (n:=0) .drop .id) &&
      SPP.check (d:=0) (n:=2) (.star .drop) .id do
    throw (IO.userError "empty domain or zero-field mismatch")
  IO.println "Terminal rows, empty domains and zero-field packets passed"

-- Exercise a constant default, a rejecting default with an exception,
-- and a composition that drops an exception when its output is rejected.
#eval do
  let set : SPP.Policy 2 8 := .assign1 (0 : Fin 2) (3 : Fin 8)
  let test : SPP.Policy 2 8 := .fieldTestFor (0 : Fin 2) (3 : Fin 8)
  let other : SPP.Policy 2 8 := .fieldTestFor (0 : Fin 2) (4 : Fin 8)
  let .sparseNode _ _ false _ defaults _ _ := (SPP.compile set {}).1.val
    | throw (IO.userError "expected a constant sparse node")
  let .sparseNode _ _ false _ exceptions _ _ := (SPP.compile test {}).1.val
    | throw (IO.userError "expected a sparse test with an exception")
  unless defaults.isEmpty && exceptions == [3] do
    throw (IO.userError "wrong sparse exception supports")
  for (p,q) in [(set.seq test,set), (set.seq other,.drop),
                (test.seq other,.drop), ((test.union other).seq set,
                  ((test.union other).seq set.star).seq set)] do
    unless SPP.compareDD p q && FieldDD.equiv p q do
      throw (IO.userError "sparse default composition disagrees with explicit packets")
  IO.println "Sparse constant and rejecting defaults passed"

#eval do
  let notValue : Fin 8 → Predicate (FieldDD.schema 2 8) :=
    fun value => .pNot (.pFieldEq ⟨(0 : Fin 2), value⟩)
  let left : SPP.Policy 2 8 := .test (notValue 3)
  let right : SPP.Policy 2 8 := .test (notValue 5)
  let write : SPP.Policy 2 8 := .assign1 (0 : Fin 2) (7 : Fin 8)
  let .sparseNode _ _ true _ ls _ _ := (SPP.compile left {}).1.val
    | throw (IO.userError "expected a diagonal sparse default")
  unless ls == [3] do throw (IO.userError "wrong diagonal exception support")
  let both : SPP.Policy 2 8 := .test (.pAnd (notValue 3) (notValue 5))
  let mixed := left.seq write
  for (p,q,expected) in [(left.seq right,both,true), (mixed,write,false),
      (mixed,left.seq (.seq write write),true)] do
    unless SPP.compareDD p q == expected && FieldDD.equiv p q == expected do
      throw (IO.userError "diagonal composition mismatch")
  IO.println "Diagonal default composition with disjoint exceptions passed"

-- Sparse union must use each operand's default when only the other has
-- an exception. The defaults here preserve the field and the exceptions drop.
#eval do
  let reject : Fin 8 → SPP.Policy 2 8 := fun value =>
    .test (.pNot (.pFieldEq ⟨(0 : Fin 2), value⟩))
  let p := reject 1
  let q := reject 5
  let disjoint := p.union q
  let .sparseNode _ _ true _ exceptions _ _ := (SPP.compile disjoint {}).1.val
    | throw (IO.userError "sparse diagonal union missed")
  unless exceptions.isEmpty &&
      SPP.compareDD disjoint .id &&
      SPP.compareDD disjoint (q.union p) &&
      FieldDD.equiv disjoint .id do
    throw (IO.userError "sparse defaults changed union semantics")
  IO.println "Sparse union with disjoint exceptions passed"

-- A default write and an identity continuation may share a node.
-- At a colliding output the two distinct continuations need an exception.
#eval do
  let set : SPP.Policy 2 8 := .assign1 (0 : Fin 2) (7 : Fin 8)
  let suffix : SPP.Policy 2 8 := .assign1 (1 : Fin 2) (4 : Fin 8)
  let combined : SPP.Policy 2 8 := .union .id (set.seq suffix)
  let .sparseNode _ (.cons _ _ .nil) true _ exceptions _ _ := (SPP.compile combined {}).1.val
    | throw (IO.userError "combined default was not recognized")
  unless exceptions == [7] do throw (IO.userError "write collision needs an exception")
  let goal : SPP.Policy 2 8 := .fieldTestFor (0 : Fin 2) (7 : Fin 8)
  let left := combined.seq goal
  let right := goal.union (set.seq suffix)
  unless SPP.compareDD left right && FieldDD.equiv left right do
    throw (IO.userError "combined default did not survive indexed composition")
  let collapse : SPP.Policy 2 8 := .assign1 (0 : Fin 2) (2 : Fin 8)
  let merged := collapse.union (collapse.seq suffix)
  unless SPP.compareDD (combined.seq collapse) merged &&
      FieldDD.equiv (combined.seq collapse) merged do
    throw (IO.userError "multiple intermediates must union in the same output bucket")
  IO.println "Combined defaults, colliding writes and shared output buckets passed"

#print axioms SPP.NodeIDs.same_iff
#print axioms SPP.star_correct

-- Structural equality, including independently allocated node functions,
-- reuses an ID. Equal fingerprints alone cannot alias two nodes.
#eval do
  let left : SPP.D 2 1 := .node 123 (fun _ => .nil)
  let other : SPP.D 2 1 := .node 123 (fun i => .cons i (.leaf true) .nil)
  let copy : SPP.D 2 1 := .node 123 (fun _ => .nil)
  let a := SPP.NodeIDs.empty.register left
  let b := a.table.register other
  let c := b.table.register copy
  unless a.id != b.id && a.id == c.id && c.table.next == 2 do
    throw (IO.userError "canonical IDs or collision handling failed")
  IO.println "Canonical node IDs reuse keys and distinguish hash collisions"

-- Depth-one composition has no nonterminal descendants. The closure
-- path leaves its root for the ID interner and avoids the ordinary pool.
#eval do
  let a : SPP.D 2 1 := .node 8 (fun i =>
    if i = 0 then .cons 0 (.leaf true) .nil else .nil)
  let b : SPP.D 2 1 := .node 9 (fun _ => .cons 1 (.leaf true) .nil)
  let (standard, ordinary) := SPP.times 1 a b {}
  let (root, childArena) := SPP.timesWithRoot false 1 a b {}
  unless ordinary.pool.size == 1 && childArena.pool.size == 0 &&
      SPP.same 1 standard.val root.val do
    throw (IO.userError "closure root must bypass ordinary interning")
  let first := SPP.NodeIDs.empty.register root.val
  let again := first.table.register standard.val
  unless first.id == again.id && again.table.next == 1 do
    throw (IO.userError "closure interner must assign the existing root ID")
  IO.println "Closure roots use a single ID interner"

#print axioms SPP.memoCompile_hit
#print axioms SPP.unionTerms_sem

-- A syntactic cache hit must avoid running its compiler callback.
#eval do
  let p : SPP.Policy 2 8 :=
    (NetKAT.fieldTestFor (0 : Fin 2) (2 : Fin 8)).seq (.assign1 (1 : Fin 2) (4 : Fin 8))
  let (result, arena) := SPP.compile p {}
  let (cached,after) := SPP.memoCompile p (fun _ => fun _ => (result,{})) arena
  unless SPP.same 2 result.val cached.val && after.compiled.size == arena.compiled.size do
    throw (IO.userError "incorrect compilation cache hit")
  let long := (List.replicate 64 p).foldl NetKAT.union .drop
  unless SPP.compareDD long p && FieldDD.equiv long p do
    throw (IO.userError "balanced compilation changed a left-associated union")
  IO.println "Repeated subterms and left-associated unions passed"

#print axioms SPP.backwardPreimage
#print axioms SPP.backwardPointCheck
#print axioms SPP.check_correct

-- Check both directions with multiple ingress packets, zero steps,
-- a guarded two-step route, and an unreachable destination.
#eval do
  let atSwitch : Fin 4 → SPP.Policy 2 4 :=
    fun value => NetKAT.fieldTestFor (0 : Fin 2) value
  let atDst : Fin 4 → SPP.Policy 2 4 :=
    fun value => NetKAT.fieldTestFor (1 : Fin 2) value
  let hop (source destination : Fin 4) :=
    ((atSwitch source).seq (atDst 1)).seq (.assign1 (0 : Fin 2) destination)
  let body := (hop 0 2).union (hop 2 3)
  let ingress := (atSwitch 0).union (atSwitch 1)
  let anchor : FieldDD.Pkt 2 4 := fun _ => 0
  for (target, isEmpty) in [(atSwitch 0,false), (atSwitch 2,false), (atSwitch 3,false),
      ((atSwitch 2).seq (atDst 0),true), ((atSwitch 3).seq (atDst 1),false)] do
    let query := (ingress.seq body.star).seq target
    let backward := ((SPP.backwardPointCheck ingress body target anchor) {}).1.val
    unless backward == isEmpty && SPP.check query .drop == isEmpty &&
        SPP.checkWithDirection false query .drop == isEmpty && FieldDD.equiv query .drop == isEmpty do
      throw (IO.userError "symbolic point checker disagrees with finite tabulation")
  IO.println "Backward preimages and forward images agree on guarded routed queries"

-- With the same endpoint tests, changing the body can change the choice.
#eval do
  let atSwitch (v : Fin 4) : SPP.Policy 1 4 := .fieldTestFor (0 : Fin 1) v
  let hop (src dst : Fin 4) : SPP.Policy 1 4 :=
    (atSwitch src).seq (.assign1 (0 : Fin 1) dst)
  let makeQuery (body : SPP.Policy 1 4) := ((atSwitch 0).seq body.star).seq (atSwitch 3)
  let fanout := makeQuery (((hop 0 1).union (hop 0 2)).union (hop 0 3))
  let fanin := makeQuery (((hop 0 3).union (hop 1 3)).union (hop 2 3))
  unless SPP.preferBackward fanout .drop && !SPP.preferBackward fanin .drop do
    throw (IO.userError "adaptive search must select both directions on asymmetric graphs")
  for query in [fanout, fanin] do
    unless SPP.check query .drop == FieldDD.equiv query .drop && !SPP.check query .drop do
      throw (IO.userError "adaptive search changed the routed reachability verdict")
  IO.println "Adaptive search chooses both directions and preserves the verdict"

#print axioms SPP.sparseEmpty_iff

-- Changing the position of a class guard preserves the projected graph
-- and the verdict. The two endpoints now see different feasible paths.
#eval do
  let atSwitch (v : Fin 4) : SPP.Policy 2 4 := .fieldTestFor (0 : Fin 2) v
  let hop (src dst cls : Fin 4) : SPP.Policy 2 4 :=
    (atSwitch src).seq ((NetKAT.fieldTestFor (1 : Fin 2) cls).seq (.assign1 (0 : Fin 2) dst))
  let makeQuery (body : SPP.Policy 2 4) := ((atSwitch 0).seq body.star).seq (atSwitch 3)
  let early := makeQuery (((hop 0 1 0).union (hop 1 2 1)).union (hop 2 3 0))
  let late := makeQuery (((hop 0 1 0).union (hop 1 2 0)).union (hop 2 3 1))
  unless !SPP.preferBackward early .drop && SPP.preferBackward late .drop do
    throw (IO.userError "the adaptive probe ignored the position of a contradictory guard")
  for query in [early,late] do
    unless SPP.check query .drop && FieldDD.equiv query .drop do
      throw (IO.userError "guard-aware selection changed the verdict")
  let rejecting : SPP.D 4 1 := .node 12 (fun i => .cons i (.leaf false) .nil)
  unless SPP.sparseEmpty 1 rejecting && !SPP.sparseEmpty 1 (SPP.unitD 1 : SPP.D 4 1) do
    throw (IO.userError "sparse emptiness did not distinguish rejecting and accepting rows")
  IO.println "Guard position changes search direction and sparse emptiness preserves verdicts"

-- The sparse union compiler must merge all continuations of a repeated
-- input key, including distinct writes and branches with different guards.
#eval do
  let rule (source cls destination : Fin 8) : SPP.Policy 2 8 :=
    (NetKAT.fieldTestFor (0 : Fin 2) source).seq
      ((NetKAT.fieldTestFor (1 : Fin 2) cls).seq (.assign1 (0 : Fin 2) destination))
  let r := rule 0 1 2
  let s := rule 0 1 3
  let t := rule 0 2 2
  let u := rule 1 1 4
  let policy := ((r.union s).union t).union (u.union r)
  let all := [r,s,t,u].foldr NetKAT.union .drop
  unless SPP.compareDD policy all && FieldDD.equiv policy all &&
      !SPP.compareDD policy ((r.union t).union u) do
    throw (IO.userError "sparse union lost a continuation at a repeated input")
  let reject : SPP.Policy 2 8 := NetKAT.test (.pNot (.pFieldEq ⟨(1 : Fin 2), (0 : Fin 8)⟩))
  let accept : SPP.Policy 2 8 := NetKAT.fieldTestFor (1 : Fin 2) (0 : Fin 8)
  unless SPP.compareDD (reject.union accept) .id && SPP.compareDD (reject.seq accept) .drop do
    throw (IO.userError "sparse field tests changed negation semantics")
  IO.println "Direct atoms and grouped input rows preserve all compiled branches"

-- Constant writes to the same output must union their distinct class
-- guards, while guards for other outputs stay independent.
#eval do
  let branch (cls dst : Fin 8) : SPP.Policy 2 8 :=
    (NetKAT.fieldTestFor (1 : Fin 2) cls).seq (.assign1 (0 : Fin 2) dst)
  let p := ((branch 0 4).union (branch 1 4)).union
    (((branch 2 5).union (branch 3 6)).union (branch 0 4))
  let guard := (NetKAT.fieldTestFor (1 : Fin 2) (0 : Fin 8)).union
    (NetKAT.fieldTestFor (1 : Fin 2) (1 : Fin 8))
  let expected := (guard.seq (.assign1 (0 : Fin 2) (4 : Fin 8))).union
    ((branch 2 5).union (branch 3 6))
  unless SPP.compareDD p expected && FieldDD.equiv p expected &&
      !SPP.compareDD p (((branch 0 4).union (branch 2 5)).union (branch 3 6)) do
    throw (IO.userError "constant-write bucketing lost or mixed packet guards")
  IO.println "Constant-write buckets preserve overlapping outputs and distinct guards"

-- A fused same-field test and write must reject other inputs and leave
-- every unmentioned field unchanged.
#eval do
  let guard : SPP.Policy 2 3 := NetKAT.fieldTestFor (1 : Fin 2) (1 : Fin 3)
  let write : SPP.Policy 2 3 := .assign1 (1 : Fin 2) (2 : Fin 3)
  let impossible : SPP.Policy 2 3 := (guard.seq write).seq guard
  let live : SPP.Policy 2 3 := (guard.seq write).seq
    (NetKAT.fieldTestFor (0 : Fin 2) (0 : Fin 3))
  unless SPP.compareDD impossible .drop && FieldDD.equiv impossible .drop &&
      !SPP.compareDD live .drop && !FieldDD.equiv live .drop do
    throw (IO.userError "same-field fusion changed a test or an untouched field")
  IO.println "Fused same-field tests and writes agree with finite tabulation"

-- Excluding two values of a ternary field keeps precisely the third.
#eval do
  let exclude (v : Fin 3) : SPP.Policy 2 3 :=
    .test (.pNot (.pFieldEq ⟨(1 : Fin 2),v⟩))
  let pair := (exclude 0).seq (exclude 1)
  let remaining : SPP.Policy 2 3 := .fieldTestFor (1 : Fin 2) (2 : Fin 3)
  unless SPP.compareDD pair remaining && FieldDD.equiv pair remaining &&
      SPP.compareDD ((exclude 0).seq (exclude 0)) (exclude 0) do
    throw (IO.userError "negative-test fusion changed the accepted field values")
  IO.println "Fused negative tests preserve repeated and distinct exclusions"

end SPPTests
