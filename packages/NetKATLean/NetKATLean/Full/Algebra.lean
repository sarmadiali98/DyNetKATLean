import NetKATLean.Full.Embedding
import NetKATLean.Core.Axioms

namespace DyNetKAT.NetKAT.Full

open KATLean

variable {schema : PacketSchema}

@[simp] theorem denote_drop : denote (.drop : Program schema) = 0 := rfl
@[simp] theorem denote_id : denote (.id : Program schema) = 1 := rfl
@[simp] theorem denote_union (p q : Program schema) :
    denote (.union p q) = denote p + denote q := rfl
@[simp] theorem denote_seq (p q : Program schema) :
    denote (.seq p q) = denote p * denote q := rfl
@[simp] theorem denote_star (p : Program schema) :
    denote (.star p) = KStar.kstar (denote p) := rfl

/-! The idempotent semiring equations of Figure 2 follow by rewriting
with the equations above and using the instances on KATLean.Rel. The
four star laws apply to arbitrary full programs. -/

theorem unroll_left (p : Program schema) :
    denote (.union .id (.seq p (.star p))) = denote (.star p) :=
  KATLean.star_unfold_left _

theorem unroll_right (p : Program schema) :
    denote (.union .id (.seq (.star p) p)) = denote (.star p) :=
  KATLean.star_unfold_right _

theorem induction_left {p q r : Program schema}
    (h : denote (.union q (.seq p r)) ≤ denote r) :
    denote (.seq (.star p) q) ≤ denote r :=
  KATLean.star_induction_left h

theorem induction_right {p q r : Program schema}
    (h : denote (.union p (.seq q r)) ≤ denote q) :
    denote (.seq p (.star r)) ≤ denote q :=
  KATLean.star_induction_right h

/-- Predicates are embedded by the relational KAT as subsets of histories. -/
theorem denote_test (a : Predicate schema) :
    denote (.test a) = Rel.tests.embed {h : History schema.Packet | satHistory a h} := rfl

/-- Negation of a predicate maps to complement in the Boolean test algebra. -/
theorem denote_test_not (a : Predicate schema) :
    denote (.test (.pNot a)) =
      Rel.tests.embed ({h : History schema.Packet | satHistory a h}ᶜ) := rfl

/-- A full-language field filter. -/
def fieldTest (f : schema.Field) (v : schema.Value f) : Program schema :=
  .test (.pFieldEq ⟨f, v⟩)

/-- Duplication commutes with any predicate because it preserves the head. -/
theorem dup_test_comm (a : Predicate schema) :
    denote (.seq .dup (.test a)) = denote (.seq (.test a) .dup) := by
  apply Rel.ext_holds
  intro h k
  change
    (∃ mid, mid = h.prepend h.head ∧ (satHistory a mid ∧ mid = k)) ↔
    (∃ mid, (satHistory a h ∧ h = mid) ∧ k = mid.prepend mid.head)
  have same : satHistory a (h.prepend h.head) ↔ satHistory a h :=
    (satHistory_iff_eval a (h.prepend h.head)).trans (satHistory_iff_eval a h).symm
  constructor
  · rintro ⟨_, rfl, ha, rfl⟩
    exact ⟨h, ⟨same.mp ha, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨ha, rfl⟩, rfl⟩
    exact ⟨h.prepend h.head, rfl, same.mpr ha, rfl⟩

/-- PA-DUP-FILTER-COMM, the only Figure 2 axiom mentioning duplication. -/
theorem dup_field_test_comm (f : schema.Field) (v : schema.Value f) :
    denote (.seq .dup (fieldTest f v)) = denote (.seq (fieldTest f v) .dup) :=
  dup_test_comm _

/-- The other packet axioms transfer via the existing derivations:
PA-MOD-MOD-COMM, PA-MOD-FILTER-COMM, PA-MOD-FILTER, PA-FILTER-MOD,
PA-MOD-MOD, PA-CONTRA and PA-MATCH-ALL (with an exhaustive value list).
The same transfer covers the six additional Boolean algebra axioms. -/
theorem denote_embed_derives {p q : NetKAT schema} (proof : Derives p q) :
    denote (embed p) = denote (embed q) :=
  Rel.ext_holds fun h k =>
    (denote_embed_iff p h k).trans ((proof.historySound h k).trans (denote_embed_iff q h k).symm)

end DyNetKAT.NetKAT.Full
