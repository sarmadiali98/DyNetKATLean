import NetKATLean.Core.Symbolic
import NetKATLean.Core.Evaluator
import Std.Data.DHashMap.Lemmas

/-! Multi-terminal field decision diagrams for small uniform finite schemas.
A branch table is a cons chain indexed by the entire field value. Identical
suffixes and leaves share storage. The tables belong to one comparison. -/
namespace DyNetKAT.NetKAT.FieldDD

abbrev schema (d n : Nat) := PacketSchema.ofFields (Fin d) (fun _ => Fin n)
abbrev Pkt (d n : Nat) := Fin d → Fin n

variable {d n : Nat}
local instance : Hashable (Pkt d n) := ⟨fun p => hash (List.ofFn p)⟩

inductive Node (d n : Nat)
  | leaf (outputs : List (Pkt d n))
  | cons (fingerprint : UInt64) (child rest : Node d n)
  | nil
  deriving DecidableEq

-- Hashing a table suffix must not recursively hash every later branch.
-- Structural equality still checks all keys on collisions.
instance : Hashable (Node d n) where
  hash
    | .nil => 0
    | .leaf xs => mixHash 1 (hash xs)
    | .cons h _ _ => h

private def link (a b : Node d n) : Node d n :=
  .cons (mixHash (hash a) (hash b)) a b

private def branches : List (Node d n) → Node d n
  | [] => .nil
  | a :: l => link a (branches l)

private def select : Node d n → Nat → Node d n
  | .cons _ a _, 0 => a
  | .cons _ _ b, i+1 => select b i
  | _, _ => .nil

private theorem select_branches (l : List (Node d n)) (i : Nat) (h : i < l.length) :
    select (branches l) i = l[i] := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

private def tab : (k : Nat) → (Pkt k n → List (Pkt d n)) → Node d n
  | 0, f => .leaf (f Fin.elim0)
  | k+1, f => branches (List.ofFn fun a : Fin n =>
      tab k (fun p => f (Fin.cons a p)))

private def walk : (k : Nat) → Node d n → Pkt k n → List (Pkt d n)
  | 0, .leaf xs, _ => xs
  | 0, _, _ => []
  | k+1, t, p => walk k (select t (p 0).val) (Fin.tail p)

private theorem walk_tab (k : Nat) (f : Pkt k n → List (Pkt d n)) (p : Pkt k n) :
    walk k (tab k f) p = f p := by
  induction k with
  | zero =>
    have he : (Fin.elim0 : Pkt 0 n) = p := funext fun i => i.elim0
    simp [tab, walk, he]
  | succ k ih =>
    rw [tab, walk, select_branches _ _ (by simp), List.getElem_ofFn, ih]
    exact congrArg f (Fin.cons_self_tail p)

def row (t : Node d n) (p : Pkt d n) := walk d t p

private def build (f : Pkt d n → List (Pkt d n)) := tab d f

@[simp] private theorem row_build (f : Pkt d n → List (Pkt d n)) (x : Pkt d n) :
    row (build f) x = f x := walk_tab _ _ _

/-- A hit has the precise requested structural key, even after a hash collision. -/
abbrev Pool (d n : Nat) := Std.DHashMap (Node d n) (fun k => {t : Node d n // t = k})

private def reuse (t : Node d n) (pool : Pool d n)
    (make : Unit → {r : Node d n // r = t} × Pool d n) :
    {r : Node d n // r = t} × Pool d n :=
  match pool.get? t with
  | some r => (r, pool)
  | none =>
    let (r, p) := make ()
    (r, p.insert r.val ⟨r.val, rfl⟩)

private def intern (t : Node d n) (pool : Pool d n) :
    {r : Node d n // r = t} × Pool d n :=
  match t with
  | .cons h a b => reuse (.cons h a b) pool fun _ =>
    let (x, s) := intern a pool
    let (y, s) := intern b s
    (⟨Node.cons h x.val y.val, by rw [x.property, y.property]⟩, s)
  | .leaf xs => reuse (.leaf xs) pool fun _ => (⟨.leaf xs, rfl⟩, pool)
  | .nil => reuse .nil pool fun _ => (⟨.nil, rfl⟩, pool)

theorem intern_correct (t : Node d n) (pool : Pool d n) :
    (intern t pool).1.val = t := (intern t pool).1.property

/-- The key is present immediately after interning, whether it was a hit or a miss. -/
theorem intern_present (t : Node d n) (pool : Pool d n) :
    ((intern t pool).2.get? t).isSome = true := by
  have present (a : Node d n) (make : Unit → {r : Node d n // r = a} × Pool d n) :
      ((reuse a pool make).2.get? a).isSome = true := by
    unfold reuse
    split
    · rename_i h
      simp [h]
    · generalize make () = pair
      obtain ⟨⟨b, hb⟩, p⟩ := pair
      subst b
      simp [Std.DHashMap.get?_insert_self]
  cases t <;> rw [intern] <;> apply present

private def step (t : Node d n) (xs : List (Pkt d n)) :=
  xs ++ ((xs.flatMap (row t)).filter (fun y => decide (y ∉ xs))).dedup

private def close (t : Node d n) : Nat → List (Pkt d n) → List (Pkt d n)
  | 0, xs => xs
  | k+1, xs =>
    let ys := step t xs
    if ys = xs then xs else close t k ys

private theorem close_succ (t : Node d n) (k : Nat) (xs : List (Pkt d n)) :
    close t (k+1) xs = close t k (step t xs) := by
  by_cases h : step t xs = xs
  · cases k <;> simp [close, h]
  · simp [close, h]

def Represents (t : Node d n) (p : NetKAT (schema d n)) : Prop :=
  ∀ x y : Pkt d n, y ∈ row t x ↔ Semantics p x y

private theorem close_correct {t : Node d n} {p : NetKAT (schema d n)}
    (ht : Represents t p) (x : Pkt d n) (k m : Nat) (xs : List (Pkt d n))
    (h : ∀ y, y ∈ xs ↔ ReachableWithin p m x y) (y : Pkt d n) :
    y ∈ close t k xs ↔ ReachableWithin p (m+k) x y := by
  induction k generalizing m xs with
  | zero => exact h y
  | succ k ih =>
    rw [close_succ, show m + (k+1) = m + 1 + k by omega]
    apply ih
    intro z
    simp only [step, List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_dedup, List.mem_flatMap,
      reachableWithin_succ_iff, h, ht _ _]
    by_cases hz : ReachableWithin p m x z <;>
      simp only [hz, not_true_eq_false, and_false, true_or, false_or, not_false_eq_true, and_true]
    rfl

private def starRow (t : Node d n) (x : Pkt d n) := close t (n^d) [x]

private theorem starRow_correct {t : Node d n} {p : NetKAT (schema d n)}
    (ht : Represents t p) (x y : Pkt d n) :
    y ∈ starRow t x ↔ Semantics (.star p) x y := by
  rw [starRow, close_correct ht x _ 0 _ (by intro z; simp [ReachableWithin]),
    Nat.zero_add, semantics_star_iff_reachableWithin, reachableWithin_iff_at_card]
  have eq : Fintype.card (Pkt d n) = n^d := by simp [Pkt, Fintype.card_fun]
  rw [← eq]
  rfl

inductive Op (d n : Nat)
  | union (a b : Node d n)
  | seq (a b : Node d n)
  | star (a : Node d n)
  | seqStar (a b : Node d n)
  deriving DecidableEq, Hashable

private def applyOp : Op d n → Node d n
  | .union a b => build fun x => row a x ∪ row b x
  | .seq a b => build fun x => ((row a x).flatMap (row b)).dedup
  | .star a => build (starRow a)
  | .seqStar a b => build fun x => ((row a x).flatMap (starRow b)).dedup

structure Arena (d n : Nat) where
  nodes : Pool d n := {}
  results : Std.DHashMap (Op d n) (fun k => {t : Node d n // t = applyOp k}) := {}
  hits : Nat := 0

private def cached (k : Op d n) (s : Arena d n) :
    {t : Node d n // t = applyOp k} × Arena d n :=
  match s.results.get? k with
  | some t => (t, { s with hits := s.hits + 1 })
  | none =>
    let (t, pool) := intern (applyOp k) s.nodes
    (t, { s with nodes := pool, results := s.results.insert k t })

theorem cached_correct (k : Op d n) (s : Arena d n) :
    (cached k s).1.val = applyOp k := (cached k s).1.property

theorem cached_repeat (k : Op d n) (s : Arena d n) :
    (cached k (cached k s).2).2.hits = (cached k s).2.hits + 1 := by
  have present : ((cached k s).2.results.get? k).isSome = true := by
    unfold cached
    split
    · rename_i h
      simp [h]
    · simp [Std.DHashMap.get?_insert_self]
  generalize (cached k s).2 = a at *
  unfold cached
  split
  · rfl
  · rename_i h
    simp [h] at present

private def atom (f : Pkt d n → List (Pkt d n)) (s : Arena d n) : Node d n × Arena d n :=
  let (r, nodes) := intern (build f) s.nodes
  (r.val, {s with nodes})

private def unary (op : Node d n → Op d n) (a : Node d n × Arena d n) :=
  let r := cached (op a.1) a.2
  (r.1.val, r.2)

private def binary (op : Node d n → Node d n → Op d n)
    (a : Node d n × Arena d n) (b : Node d n × Arena d n) :=
  unary (op a.1) b

def compile : NetKAT (schema d n) → Arena d n → Node d n × Arena d n
  | .drop, s => atom (fun _ => []) s
  | .id, s => atom (fun x => [x]) s
  | .test t, s => atom (fun x => if t.eval x then [x] else []) s
  | .completeTest a, s => atom (fun x => @ite _ (x = a) ((schema d n).packetEq x a) [x] []) s
  | .assign1 f a, s => atom (fun x => [(schema d n).model.update f a x]) s
  | .union p q, s =>
    let a := compile p s
    binary .union a (compile q a.2)
  | .seq p (.star q), s =>
    let a := compile p s
    binary .seqStar a (compile q a.2)
  | .seq p q, s =>
    let a := compile p s
    binary .seq a (compile q a.2)
  | .star p, s => unary .star (compile p s)

private theorem atom_eq (f : Pkt d n → List (Pkt d n)) (s : Arena d n) :
    (atom f s).1 = build f := intern_correct _ _

private theorem unary_eq (op : Node d n → Op d n) (a : Node d n × Arena d n) :
    (unary op a).1 = applyOp (op a.1) := cached_correct _ _

theorem compile_correct (p : NetKAT (schema d n)) (s : Arena d n) :
    Represents (compile p s).1 p := by
  fun_induction compile p s <;> intro x y <;>
    simp only [compile, atom_eq, binary, unary_eq, applyOp, row_build, List.mem_union_iff,
      List.mem_dedup, List.mem_flatMap, List.mem_singleton, Semantics, Predicate.holds]
  case case1 => simp
  case case2 => exact eq_comm
  case case9 p s hp => exact starRow_correct hp x y
  case case3 =>
    split <;> rename_i h <;> simp only [h, List.mem_singleton, true_and,
      false_and, List.not_mem_nil, not_false_eq_true] <;> first | exact eq_comm | simp_all
  case case4 =>
    rw [holdsComplete_iff_eq]
    split <;> rename_i h <;> simp only [h, List.mem_singleton, true_and,
      false_and, List.not_mem_nil, not_false_eq_true]
    exact eq_comm
  case case6 => rename_i hp hq; exact or_congr (hp x y) (hq x y)
  case case7 =>
    rename_i hp hq
    exact exists_congr fun z => and_congr (hp x z) (starRow_correct hq z y)
  case case8 =>
    rename_i hp hq
    exact exists_congr fun z => and_congr (hp x z) (hq z y)

private def same (a b : List (Pkt d n)) : Bool :=
  a.all (fun p => decide (p ∈ b)) && b.all (fun p => decide (p ∈ a))

private theorem same_iff (a b : List (Pkt d n)) :
    same a b = true ↔ ∀ y, y ∈ a ↔ y ∈ b := by
  simp only [same, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h y => ⟨h.1 y, h.2 y⟩, fun h => ⟨fun y => (h y).mp, fun y => (h y).mpr⟩⟩

def equiv (p q : NetKAT (schema d n)) : Bool :=
  let a := compile p {}
  let b := compile q a.2
  decide (∀ x : Pkt d n, same (row a.1 x) (row b.1 x) = true)

theorem equiv_correct (p q : NetKAT (schema d n)) :
    equiv p q = true ↔ ∀ i o, Semantics p i o ↔ Semantics q i o := by
  simp only [equiv, decide_eq_true_eq, same_iff]
  exact forall_congr' fun x => forall_congr' fun y =>
    iff_congr (compile_correct p _ x y) (compile_correct q _ x y)

namespace Factored

-- A missing field is preserved. A written field has a nonempty set of choices.
abbrev Values (n : Nat) := Fin n × List (Fin n)
abbrev Block (d n : Nat) := Fin d → Option (Values n)
def vals (v : Values n) := v.1 :: v.2

def allows (b : Block d n) (x y : Pkt d n) : Prop :=
  ∀ f, match b f with
    | none => x f = y f
    | some v => y f ∈ vals v

def compose (a b : Block d n) : Block d n :=
  fun f => match b f with
    | none => a f
    | some v => some v

theorem compose_iff (a b : Block d n) (x y : Pkt d n) :
    allows (compose a b) x y ↔ ∃ m, allows a x m ∧ allows b m y := by
  constructor
  · intro h
    let m : Pkt d n := fun f => match b f with
      | none => y f
      | some _ => match a f with
        | none => x f
        | some v => v.1
    refine ⟨m, ?_, ?_⟩ <;> intro f <;> specialize h f <;>
      cases hb : b f <;> cases ha : a f <;> simp [compose, m, hb, ha, vals] at * <;> assumption
  · rintro ⟨m, ha, hb⟩ f
    specialize ha f
    specialize hb f
    cases eb : b f <;> cases ea : a f <;> simp [compose, eb, ea] at * <;> first | assumption | exact ha.trans hb | exact hb ▸ ha

def write (f : Fin d) (v : Values n) : Block d n :=
  fun g => if g = f then some v else none

theorem write_iff (f : Fin d) (v : Values n) (x y : Pkt d n) :
    allows (write f v) x y ↔ y f ∈ vals v ∧ ∀ g, g ≠ f → x g = y g := by
  constructor
  · intro h
    exact ⟨by simpa [write] using h f, fun g hg => by simpa [write, hg] using h g⟩
  · intro h g
    by_cases e : g = f
    · subst g; simpa [write] using h.1
    · simpa [write, e] using h.2 g e

-- Only combine alternatives that both write the same single field.
def choices : NetKAT (schema d n) → Option (Fin d × Values n)
  | .assign1 f v => some (f, v, [])
  | .union p q => do
    let (f, a) ← choices p
    let (g, b) ← choices q
    if f = g then some (f, a.1, a.2 ++ vals b) else none
  | _ => none

theorem choices_ok (p : NetKAT (schema d n)) (f : Fin d) (v : Values n)
    (h : choices p = some (f,v)) (x y : Pkt d n) :
    Semantics p x y ↔ allows (write f v) x y := by
  induction p generalizing f v <;> simp [choices, Option.bind_eq_some_iff] at h
  case assign1 =>
    obtain ⟨rfl, rfl⟩ := h
    rw [write_iff]
    rename_i i u
    change y = Function.update x i u ↔ _
    simp only [vals, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Function.update_self .., fun g hg => (Function.update_of_ne hg ..).symm⟩
    · intro h
      funext g
      by_cases e : g = i
      · subst g; simpa using h.1
      · rw [Function.update_of_ne e]; exact (h.2 g e).symm
  case union p q hp hq =>
    obtain ⟨i, a, as, ha, j, b, bs, hb, rfl, rfl, rfl⟩ := h
    rw [Semantics, hp _ _ ha, hq _ _ hb, write_iff, write_iff, write_iff]
    simp [vals, or_and_right, or_assoc]

def compileBlock : NetKAT (schema d n) → Option (Block d n)
  | .seq p q => do
    let a ← compileBlock p
    let b ← compileBlock q
    return compose a b
  | p => (choices p).map fun (f,v) => write f v

theorem compile_ok (p : NetKAT (schema d n)) (b : Block d n)
    (h : compileBlock p = some b) (x y : Pkt d n) :
    Semantics p x y ↔ allows b x y := by
  fun_induction compileBlock p generalizing b x y
  case case1 p q hp hq =>
    simp [compileBlock, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, c, hc, rfl⟩ := h
    rw [Semantics, compose_iff]
    exact exists_congr fun m => and_congr (hp _ ha x m) (hq _ hc m y)
  case case2 =>
    rw [compileBlock] at h <;> try assumption
    simp [Option.map_eq_some_iff] at h
    obtain ⟨f,v,vs,hv,rfl⟩ := h
    exact choices_ok _ _ _ hv x y

end Factored

/-- Identical independent writes certify equivalence. Any other case,
including a difference in choice order, goes to the complete checker. -/
def certified (p q : NetKAT (schema d n)) : Bool :=
  match Factored.compileBlock p, Factored.compileBlock q with
  | some a, some b => decide (∀ f, a f = b f)
  | _, _ => false

theorem certified_sound (p q : NetKAT (schema d n)) (h : certified p q = true) :
    ∀ x y, Semantics p x y ↔ Semantics q x y := by
  unfold certified at h
  split at h
  · rename_i a b ha hb
    have e : a = b := funext (of_decide_eq_true h)
    subst b
    exact fun x y => (Factored.compile_ok p _ ha x y).trans (Factored.compile_ok q _ hb x y).symm
  · contradiction

def check (p q : NetKAT (schema d n)) : Bool :=
  if certified p q then true
  else if n^d ≤ 256 then equiv p q else netkatNativeEquivFinite p q

theorem check_eq (p q : NetKAT (schema d n)) :
    check p q = netkatNativeEquivFinite p q := by
  unfold check
  split
  · rename_i h
    exact ((netkatNativeEquivFinite_correct p q).mpr (certified_sound p q h)).symm
  split
  · exact Bool.eq_iff_iff.mpr ((equiv_correct p q).trans
      (netkatNativeEquivFinite_correct p q).symm)
  · rfl

end DyNetKAT.NetKAT.FieldDD
