import NetKATLean.PacketAdapter.Guard

namespace KATLean.NetKAT.Guard
open Native.Boolean

private def raise (g : Guard n) : Guard (n+1) :=
  ⟨lift g.1, reduced_lift _ g.2⟩

private def merge (erase : Bool) (l r : Guard n) : Guard (n+1) :=
  if erase then raise (if l = r then l else disj l r)
  else ⟨mk l.1 r.1, reduced_mk _ _ l.2 r.2⟩

private theorem project_lift (d : Diagram n) (e : Fin (n+1) → Bool) :
    project (lift d) e = raise (project d (fun i => e i.succ)) := by
  cases d with
  | leaf b => cases b <;> rfl
  | _ => rfl

private theorem project_mk (l r : Diagram n) (e : Fin (n+1) → Bool) :
    project (mk l r) e = merge (e 0) (project l (fun i => e i.succ))
      (project r (fun i => e i.succ)) := by
  have idem (a : Guard n) : disj a a = a := by
    apply (guard_ext _ _).mpr
    simp
  unfold mk
  split
  · subst r
    rw [project_lift]
    cases e 0 <;> simp [merge, mk, raise]
  · simp only [project, merge, raise]
    split
    · split <;> simp_all [idem]
    · rfl

/-- Relational product. Eliminate a hidden bit as soon as its two
branches are available, without constructing the full join. -/
def product : {n : Nat} → Diagram n → Diagram n → (Fin n → Bool) → Guard n
  | _, .leaf b, q, e => if b then project q e else falsity
  | _, p, .leaf b, e => if b then project p e else falsity
  | _+1, .skip p, .skip q, e => raise (product p q (fun i => e i.succ))
  | _+1, p, q, e =>
    merge (e 0) (product (low p) (low q) (fun i => e i.succ))
      (product (high p) (high q) (fun i => e i.succ))
termination_by n _ _ _ => n

theorem product_correct (p q : Diagram n) (e : Fin n → Bool) :
    product p q e = project (apply (· && ·) n p q) e := by
  induction n with
  | zero => cases p with | leaf a => cases q with | leaf b => cases a <;> cases b <;> simp [product, apply, project, test]
  | succ n ih =>
    cases p with
    | leaf b => cases b <;> simp [product, apply_succ, unary, project, test]
    | skip p =>
      cases q with
      | leaf b => cases b <;> simp [product, apply_succ, unary, project, test]
      | skip q => simp [product, apply_succ, low, high, ih, project_lift]
      | node l r =>
        by_cases h : l = r
        · subst r
          simp [product, apply_succ, low, high, ih, ← project_mk, mk]
        · simp [product, apply_succ, low, high, ih, h, project_mk]
    | node l r =>
      cases q with
      | leaf b => cases b <;> simp [product, apply_succ, unary, project, test]
      | skip q | node _ _ =>
        simp only [product, apply_succ, ih]
        split
        · rename_i h
          rw [← project_mk, h.1, h.2, mk, if_pos rfl]
        · rw [project_mk]

end KATLean.NetKAT.Guard
