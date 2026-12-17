import NetKATLean.Core.SPP

namespace DyNetKAT.NetKAT.SPP

open FieldDD (Pkt)

variable {n k : Nat}
local instance : DecidableEq (Row n k) := req inferInstance

/-- Intersection or left difference of two packet relations. Only the left
relation's stored output keys can contribute to the result. -/
def regionOp (subtract : Bool) (a b : R k n) : R k n :=
  fun x y => a x y ∧ (if subtract then ¬ b x y else b x y)

def regionCombine (subtract : Bool) : (k : Nat) → (a b : D n k) →
    M n (Cert (regionOp subtract (eval k a) (eval k b)))
  | 0, .leaf a, .leaf b =>
    pure ⟨.leaf (a && (if subtract then !b else b)), by
      funext x y
      cases subtract <;> cases a <;> cases b <;> simp [regionOp,eval]⟩
  | k+1, a, b => do
    if h : a = b then
      if s : subtract = true then
        return ⟨zero _, by subst b; funext x y; simp [s,regionOp]⟩
      else
        return ⟨a, by subst b; have hs : subtract = false := Bool.eq_false_of_not_eq_true s
                      funext x y; simp [hs,regionOp]⟩
    else if ha : a = zero (k+1) then
      return ⟨a,by rw [ha]; funext x y; simp [regionOp]⟩
    else if hb : b = zero (k+1) then
      if s : subtract = true then
        return ⟨a,by rw [hb]; funext x y; simp [s,regionOp]⟩
      else
        return ⟨b,by rw [hb]; have hs : subtract = false := Bool.eq_false_of_not_eq_true s
                     funext x y; simp [hs,regionOp]⟩
    else
      build (regionOp subtract (eval (k+1) a) (eval (k+1) b))
        (fun i => (view a i, view b i))
        (by intro i j h x y
            obtain ⟨hl,hr⟩ := Prod.mk.inj h
            simp [regionOp,eval,hl,hr])
        (fun i => keys (view a i))
        (by intro i j x y h; exact present h.1)
        (fun i j => do
          let child ← regionCombine subtract k (get j (view a i)) (get j (view b i))
          return ⟨child.val, by rw [child.property]; funext x y; simp [regionOp,eval]⟩)

theorem regionCombine_correct (subtract : Bool) (a b : D n k) (x y : Pkt k n) :
    eval k (regionCombine subtract k a b {}).1.val x y ↔
      eval k a x y ∧ (if subtract then ¬ eval k b x y else eval k b x y) := by
  rw [(regionCombine subtract k a b {}).1.property]
  rfl

theorem sparseEmpty_eq_true (a : D n k) :
    sparseEmpty k a = true ↔ ∀ x y, ¬ eval k a x y := by
  rw [sparseEmpty_iff]
  constructor
  · intro eq x y; rw [eq]; exact eval_zero x y
  · intro h; funext x y; apply propext; simp [h x y]

/-- Convert the outputs of a diagram at one anchor into an identity
relation restricted to those packets. -/
def diagonalRegion : (k : Nat) → (anchor : Pkt k n) → (t : D n k) →
    M n (Cert (fun x y => x = y ∧ eval k t anchor y))
  | 0, _, .leaf b => pure ⟨.leaf b, by
      funext x y
      have eq : x = y := funext fun i => i.elim0
      simp [eval,eq]⟩
  | k+1, anchor, t => do
    let row := view t (anchor 0)
    build (fun x y => x = y ∧ eval (k+1) t anchor y) id
      (by intro i j h; change i = j at h; subst j; simp)
      (fun i => [i])
      (by intro i j x y h
          exact List.mem_singleton.mpr (congrFun h.1 0).symm)
      (fun i j => do
        if h : i = j then
          let tail ← diagonalRegion k (Fin.tail anchor) (get i row)
          return ⟨tail.val,by rw [tail.property]; subst j; funext x y; simp [eval,row]⟩
        else
          return ⟨zero k,by
            funext x y
            have ne : Fin.cons (α := fun _ : Fin (k+1) => Fin n) i x ≠ Fin.cons j y :=
              fun eq => h (by simpa using congrFun eq 0)
            simp [ne]⟩)

end DyNetKAT.NetKAT.SPP
