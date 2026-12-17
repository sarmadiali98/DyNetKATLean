import NetKATLean.Core.SPP
import NetKATLean.Core.SymbolicDerives

/-! Public correctness statements for the finite symbolic packet program backend.
The compiler and cache operations return subtypes. Their proofs are erased by
Lean's compiler. None of the statements require a collision-free hash. -/
namespace DyNetKAT.NetKAT.SPP
variable {n k d : Nat}

theorem intern_correct (a : D n k) (s : Arena n) :
    (intern a s).1.val = a := (intern a s).1.property

theorem intern_repeat (a : D n k) (s : Arena n) :
    intern a (intern a s).2 = intern a s := by
  unfold intern
  cases h : s.pool.get? ⟨k,a⟩ <;> simp [h, Std.DHashMap.get?_insert_self]

theorem compact_correct (f : Fin n → Row n k) :
    (compact f).val = f := (compact f).property

/-- The default may be any function of the input, including a diagonal.
Only the choice of representation depends on the majority heuristic. -/
theorem compress_correct (f base : Fin n → Row n k) (i : Fin n) :
    (compress f base).val i = f i :=
  congrFun (compress f base).property i

/-- Even when the smart constructor collapses a zero or an identity, the
skipped input must emerge unchanged and the suffix must satisfy t. -/
theorem liftField_correct (t : D n k) (s : Arena n) (x y : FieldDD.Pkt (k+1) n) :
    eval (k+1) (liftField t (useArena := true) s).1.val x y ↔
      x 0 = y 0 ∧ eval k t (Fin.tail x) (Fin.tail y) := by
  rw [(liftField t (useArena := true) s).1.property]

/-- Joining two skipped fields requires just one common middle value.
This statement also covers union by taking m = false. -/
theorem skip_correct (m : Bool) (u v : D n k) (h g : UInt64) (x y : FieldDD.Pkt (k+1) n) :
    op m (eval (k+1) (widen h k (k+1) (by omega) u)) (eval (k+1) (widen g k (k+1) (by omega) v)) x y ↔
      x 0 = y 0 ∧ op m (eval k u) (eval k v) (Fin.tail x) (Fin.tail y) :=
  skip_op m _ _ u v (diagonal (by intro i; simp [widen,view]))
    (diagonal (by intro i; simp [widen,view])) x y

theorem memo_correct (m : Bool) (a b : D n k)
    (run : Unit → M n (Cert (op m (eval k a) (eval k b)))) (s : Arena n) :
    eval k (memo m a b run s).1.val = op m (eval k a) (eval k b) :=
  (memo m a b run s).1.property

/-- The second lookup of an operation needs no recomputation. -/
theorem memo_repeat (m : Bool) (a b : D n k)
    (run again : Unit → M n (Cert (op m (eval k a) (eval k b)))) (s : Arena n) :
    memo m a b again (memo m a b run s).2 = memo m a b run s := by
  simp only [memo]
  cases h : s.cache.get? ⟨k,m,a,b⟩ with
  | some v => simp [h]
  | none =>
    cases run () s with | mk v s' =>
    simp [Std.DHashMap.get?_insert_self]

theorem plus_correct (a b : D n k) (s : Arena n) (x y : FieldDD.Pkt k n) :
    eval k (plus k a b s).1.val x y ↔ eval k a x y ∨ eval k b x y := by
  rw [(plus k a b s).1.property]; rfl

theorem times_correct (a b : D n k) (s : Arena n) (x y : FieldDD.Pkt k n) :
    eval k (times k a b s).1.val x y ↔ ∃ z, eval k a x z ∧ eval k b z y := by
  rw [(times k a b s).1.property]; rfl

theorem star_correct (p : Policy d n) (a : Cert (Semantics p)) (s : Arena n) :
    eval d (star p a s).1.val = StarClosure (Semantics p) := by
  rw [(star p a s).1.property]; rfl

theorem seqStar_correct (p q : Policy d n) (a : Cert (Semantics p))
    (b : Cert (Semantics q)) (s : Arena n) :
    eval d (seqStar p q a b s).1.val = Semantics (.seq p (.star q)) :=
  (seqStar p q a b s).1.property

theorem compile_correct (p : Policy d n) (s : Arena n) :
    eval d (compile p s).1.val = Semantics p := (compile p s).1.property

theorem check_eq (p q : Policy d n) :
    check p q = netkatNativeEquivFinite p q :=
  Bool.eq_iff_iff.mpr ((check_correct p q).trans (netkatNativeEquivFinite_correct p q).symm)

theorem check_iff_derives (p q : Policy d n) :
    check p q = true ↔ Derives p q := by
  rw [check_eq, netkatNativeEquivFinite_iff_derives]

end DyNetKAT.NetKAT.SPP
