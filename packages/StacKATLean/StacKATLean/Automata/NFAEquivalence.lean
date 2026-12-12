import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import StacKATLean.Automata.Subset

namespace StacKATLean.PushPop.TraceNFA

open Relation

variable {α QA QB : Type} [Fintype QA] [DecidableEq QA] [Fintype QB] [DecidableEq QB]
    [DecidableEq α] (A : TraceNFA α QA) (B : TraceNFA α QB)

abbrev ProductState (QA QB : Type) := Finset QA × Finset QB

def productAlphabet : Finset α := A.alphabetSupport ∪ B.alphabetSupport

def productStart : ProductState QA QB := (A.subsetStart,B.subsetStart)

def productStep (p : ProductState QA QB) (a : α) : ProductState QA QB :=
  (A.subsetStep p.1 a,B.subsetStep p.2 a)

def productSuccessors (p : ProductState QA QB) : Finset (ProductState QA QB) :=
  (productAlphabet A B).image (productStep A B p)

theorem mem_productSuccessors (p q : ProductState QA QB) :
    q ∈ productSuccessors A B p ↔ ∃ a ∈ productAlphabet A B, productStep A B p a = q :=
  Finset.mem_image

def runProduct (p : ProductState QA QB) (w : List α) : ProductState QA QB :=
  w.foldl (productStep A B) p

theorem runProduct_components (p : ProductState QA QB) (w : List α) :
    runProduct A B p w = (A.runSubsets p.1 w,B.runSubsets p.2 w) := by
  induction w generalizing p with
  | nil => exact (Prod.eta p).symm
  | cons a w ih => exact ih (productStep A B p a)

def productMismatch (p : ProductState QA QB) : Bool :=
  A.subsetAccept p.1 != B.subsetAccept p.2

omit [DecidableEq α] in
private theorem productMismatch_false (p : ProductState QA QB) :
    productMismatch A B p = false ↔ A.subsetAccept p.1 = B.subsetAccept p.2 := by
  unfold productMismatch
  cases A.subsetAccept p.1 <;> cases B.subsetAccept p.2 <;> decide

/-- This capacity is computed from the two input state cardinalities.
The proof uses powerset cardinality; the algorithm never enumerates them. -/
def productCapacity (QA QB : Type) [Fintype QA] [Fintype QB] : Nat :=
  2 ^ Fintype.card QA * 2 ^ Fintype.card QB

omit [DecidableEq QA] [DecidableEq QB] in
theorem productCapacity_eq_card :
    productCapacity QA QB = Fintype.card (ProductState QA QB) := by
  simp [productCapacity, ProductState, Fintype.card_prod, Fintype.card_finset]

def productReachable : Finset (ProductState QA QB) :=
  FiniteReachability.reachable (productSuccessors A B) (productCapacity QA QB)
    (fun S => by rw [productCapacity_eq_card]; exact S.card_le_univ) {productStart A B}

/-- Exact reachability in the graph restricted to the union of input labels. -/
theorem mem_productReachable (p : ProductState QA QB) :
    p ∈ productReachable A B ↔
      ∃ w : List α, (∀ a ∈ w, a ∈ productAlphabet A B) ∧ runProduct A B (productStart A B) w = p := by
  rw [productReachable, FiniteReachability.mem_reachable]
  constructor
  · rintro ⟨q,hq,path⟩
    obtain rfl := Finset.mem_singleton.mp hq
    induction path with
    | refl => exact ⟨[],by simp,rfl⟩
    | tail _ edge ih =>
      obtain ⟨w,all,eq⟩ := ih
      obtain ⟨a,ha,step⟩ := (mem_productSuccessors A B _ _).mp edge
      refine ⟨w ++ [a], ?_, ?_⟩
      · intro b hb
        rcases List.mem_append.mp hb with old | new
        · exact all b old
        · obtain rfl := List.mem_singleton.mp new
          exact ha
      · rw [runProduct,List.foldl_append]
        change productStep A B (runProduct A B (productStart A B) w) a = _
        rw [eq,step]
  · have follow : ∀ (w : List α) (q : ProductState QA QB),
        (∀ a ∈ w, a ∈ productAlphabet A B) →
        ReflTransGen (fun p r => r ∈ productSuccessors A B p) q (runProduct A B q w) := by
      intro w
      induction w with
      | nil => exact fun _ _ => .refl
      | cons a w ih =>
        intro q all
        have first := (mem_productSuccessors A B q _).mpr ⟨a,all a List.mem_cons_self,rfl⟩
        exact (ih (productStep A B q a) (fun b hb => all b (List.mem_cons_of_mem _ hb))).head first
    rintro ⟨w,all,rfl⟩
    exact ⟨_,Finset.mem_singleton_self _,follow w _ all⟩

private theorem productStep_absent (p : ProductState QA QB) {a : α}
    (absent : a ∉ productAlphabet A B) : productStep A B p a = (∅,∅) := by
  have ha : a ∉ A.alphabetSupport := fun h => absent (Finset.mem_union_left _ h)
  have hb : a ∉ B.alphabetSupport := fun h => absent (Finset.mem_union_right _ h)
  simp [productStep,A.subsetStep_absent _ ha,B.subsetStep_absent _ hb]

private theorem runProduct_empty (w : List α) :
    runProduct A B (∅,∅) w = (∅,∅) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change runProduct A B (productStep A B (∅,∅) a) w = _
    simpa [productStep] using ih

/-- A word containing a label absent from both automata takes both
components to the empty subset for the remainder of the word. -/
theorem runProduct_unsupported (p : ProductState QA QB) (w : List α)
    (unsupported : ¬ ∀ a ∈ w, a ∈ productAlphabet A B) :
    runProduct A B p w = (∅,∅) := by
  induction w generalizing p with
  | nil => exact (unsupported (by simp)).elim
  | cons a w ih =>
    change runProduct A B (productStep A B p a) w = _
    by_cases ha : a ∈ productAlphabet A B
    · exact ih _ (fun all => unsupported (List.forall_mem_cons.mpr ⟨ha,all⟩))
    · rw [productStep_absent A B p ha,runProduct_empty]

theorem productMismatch_run (w : List α) :
    productMismatch A B (runProduct A B (productStart A B) w) = false ↔
      A.acceptsSubset w = B.acceptsSubset w := by
  rw [productMismatch_false,runProduct_components]
  rfl

/-- Explore reachable subset pairs and test for acceptance disagreement. -/
def decideNFAEquiv : Bool :=
  decide (∀ p ∈ productReachable A B, productMismatch A B p = false)

theorem decideNFAEquiv_correct : decideNFAEquiv A B = true ↔ A.language = B.language := by
  rw [decideNFAEquiv,decide_eq_true_eq]
  constructor
  · intro noMismatch
    apply Language.ext
    intro w
    have same : A.acceptsSubset w = B.acceptsSubset w := by
      apply (productMismatch_run A B w).mp
      by_cases supported : ∀ a ∈ w, a ∈ productAlphabet A B
      · exact noMismatch _ ((mem_productReachable A B _).mpr ⟨w,supported,rfl⟩)
      · rw [runProduct_unsupported A B _ w supported]
        simp [productMismatch,subsetAccept]
    rw [← A.acceptsSubset_correct,← B.acceptsSubset_correct,same]
  · intro equal p reachable
    obtain ⟨w,_,rfl⟩ := (mem_productReachable A B p).mp reachable
    apply (productMismatch_run A B w).mpr
    have membership := (A.acceptsSubset_correct w).trans
      ((Language.ext_iff.mp equal w).trans (B.acceptsSubset_correct w).symm)
    cases ha : A.acceptsSubset w <;> cases hb : B.acceptsSubset w <;> simp_all

end StacKATLean.PushPop.TraceNFA
