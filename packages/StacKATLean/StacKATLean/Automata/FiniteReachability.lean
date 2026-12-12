import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Logic.Relation

namespace StacKATLean.FiniteReachability

open Relation

variable {Q : Type} [DecidableEq Q]

private def fresh (next : Q → Finset Q) (seen frontier : Finset Q) : Finset Q :=
  frontier.biUnion next \ seen

private theorem card_grows (next : Q → Finset Q) (seen frontier : Finset Q)
    (nonempty : fresh next seen frontier ≠ ∅) :
    seen.card < (seen ∪ fresh next seen frontier).card := by
  obtain ⟨q,hq⟩ := Finset.nonempty_iff_ne_empty.mpr nonempty
  have absent := (Finset.mem_sdiff.mp hq).2
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
  intro eq
  exact absent (eq.symm ▸ Finset.mem_union_right seen hq)

private theorem remaining_decreases (next : Q → Finset Q) (bound : Nat)
    (capacity : ∀ S : Finset Q, S.card ≤ bound) (seen frontier : Finset Q)
    (nonempty : fresh next seen frontier ≠ ∅) :
    bound - (seen ∪ fresh next seen frontier).card < bound - seen.card := by
  have grows := card_grows next seen frontier nonempty
  have limit := capacity (seen ∪ fresh next seen frontier)
  omega

/-- Only the newest frontier is expanded. The numerical capacity is used
for termination; the procedure never constructs a table of all states. -/
private def explore (next : Q → Finset Q) (bound : Nat) (capacity : ∀ S : Finset Q, S.card ≤ bound)
    (seen frontier : Finset Q) : Finset Q :=
  let new := fresh next seen frontier
  if new = ∅ then seen
  else explore next bound capacity (seen ∪ new) new
termination_by bound - seen.card
decreasing_by exact remaining_decreases next bound capacity seen frontier ‹_›

private theorem explore_spec (next : Q → Finset Q) (bound : Nat)
    (capacity : ∀ S : Finset Q, S.card ≤ bound) (seen frontier : Finset Q)
    (processed : ∀ q ∈ seen, q ∉ frontier → next q ⊆ seen)
    (P : Q → Prop) (stable : ∀ p q, P p → q ∈ next p → P q)
    (seenOK : ∀ q ∈ seen, P q) (frontierOK : ∀ q ∈ frontier, P q) :
    let out := explore next bound capacity seen frontier
    seen ⊆ out ∧ (∀ q ∈ out, next q ⊆ out) ∧ ∀ q ∈ out, P q := by
  rw [explore]
  dsimp only
  split
  · next exhausted =>
    refine ⟨Finset.Subset.refl _, ?_, seenOK⟩
    intro q hq r edge
    by_cases active : q ∈ frontier
    · by_contra absent
      have newEdge : r ∈ fresh next seen frontier :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨q,active,edge⟩,absent⟩
      rw [exhausted] at newEdge
      exact Finset.not_mem_empty _ newEdge
    · exact processed q hq active edge
  · next grows =>
    let new := fresh next seen frontier
    have covered : ∀ q ∈ seen ∪ new, q ∉ new → next q ⊆ seen ∪ new := by
      intro q hq notNew r edge
      have old := (Finset.mem_union.mp hq).resolve_right notNew
      by_cases active : q ∈ frontier
      · by_cases present : r ∈ seen
        · exact Finset.mem_union_left _ present
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr ⟨q,active,edge⟩,present⟩)
      · exact Finset.mem_union_left _ (processed q old active edge)
    have newOK : ∀ q ∈ new, P q := by
      intro q hq
      obtain ⟨p,hp,edge⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hq).1
      exact stable p q (frontierOK p hp) edge
    have unionOK : ∀ q ∈ seen ∪ new, P q :=
      fun q h => (Finset.mem_union.mp h).elim (seenOK q) (newOK q)
    obtain ⟨sub,closed,sound⟩ := explore_spec next bound capacity (seen ∪ new) new
      covered P stable unionOK newOK
    exact ⟨Finset.subset_union_left.trans sub,closed,sound⟩
termination_by bound - seen.card
decreasing_by exact remaining_decreases next bound capacity seen frontier ‹_›

def reachable (next : Q → Finset Q) (bound : Nat) (capacity : ∀ S : Finset Q, S.card ≤ bound)
    (roots : Finset Q) : Finset Q :=
  explore next bound capacity roots roots

/-- Sound and complete for finite paths from any root, including zero steps. -/
theorem mem_reachable (next : Q → Finset Q) (bound : Nat) (capacity : ∀ S : Finset Q, S.card ≤ bound)
    (roots : Finset Q) (q : Q) :
    q ∈ reachable next bound capacity roots ↔
      ∃ p ∈ roots, ReflTransGen (fun p r => r ∈ next p) p q := by
  let P := fun q => ∃ p ∈ roots, ReflTransGen (fun p r => r ∈ next p) p q
  have rootOK : ∀ p ∈ roots, P p := fun p hp => ⟨p,hp,.refl⟩
  have stepOK : ∀ p q, P p → q ∈ next p → P q := by
    rintro p q ⟨r,hr,path⟩ edge
    exact ⟨r,hr,path.tail edge⟩
  obtain ⟨initial,closed,sound⟩ := explore_spec next bound capacity roots roots
    (fun q h nh => (nh h).elim) P stepOK rootOK rootOK
  refine ⟨sound q, ?_⟩
  rintro ⟨p,hp,path⟩
  induction path with
  | refl => exact initial hp
  | tail _ edge ih => exact closed _ ih edge

end StacKATLean.FiniteReachability
