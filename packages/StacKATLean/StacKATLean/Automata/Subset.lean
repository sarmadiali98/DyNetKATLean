import StacKATLean.Automata.FiniteReachability
import StacKATLean.PushPop.TraceNFA

namespace StacKATLean.PushPop.TraceNFA

open Relation

variable {α Q : Type} [Fintype Q] [DecidableEq Q] (A : TraceNFA α Q)

private def epsilonSuccessors (p : Q) : Finset Q :=
  (A.epsilon.filter (fun e => e.1 = p)).image Prod.snd

private theorem mem_epsilonSuccessors {p q : Q} :
    q ∈ A.epsilonSuccessors p ↔ (p,q) ∈ A.epsilon := by
  simp [epsilonSuccessors]

def epsilonClosure (S : Finset Q) : Finset Q :=
  FiniteReachability.reachable A.epsilonSuccessors (Fintype.card Q) Finset.card_le_univ S

theorem mem_epsilonClosure {S : Finset Q} {q : Q} :
    q ∈ A.epsilonClosure S ↔ ∃ p ∈ S, A.toTraceGraph.Path p [] q := by
  rw [epsilonClosure, FiniteReachability.mem_reachable]
  constructor
  · rintro ⟨p,hp,path⟩
    refine ⟨p,hp,?_⟩
    induction path with
    | refl => exact .nil _
    | tail _ edge ih => exact ih.append (TraceGraph.skip ((A.mem_epsilonSuccessors).mp edge))
  · rintro ⟨p,hp,path⟩
    generalize h : ([] : List α) = w at path
    refine ⟨p,hp,?_⟩
    clear hp
    induction path with
    | nil => exact .refl
    | silent edge _ ih => exact (ih h).head ((A.mem_epsilonSuccessors).mpr edge)
    | letter => contradiction

def EpsilonClosed (S : Finset Q) : Prop :=
  ∀ p ∈ S, ∀ q, (p,q) ∈ A.epsilon → q ∈ S

theorem subset_epsilonClosure (S : Finset Q) : S ⊆ A.epsilonClosure S :=
  fun p h => A.mem_epsilonClosure.mpr ⟨p,h,.nil _⟩

theorem epsilonClosure_closed (S : Finset Q) : A.EpsilonClosed (A.epsilonClosure S) := by
  intro p hp q edge
  obtain ⟨r,hr,path⟩ := A.mem_epsilonClosure.mp hp
  exact A.mem_epsilonClosure.mpr ⟨r,hr,path.append (TraceGraph.skip edge)⟩

theorem epsilonClosure_least {S T : Finset Q} (sub : S ⊆ T) (closed : A.EpsilonClosed T) :
    A.epsilonClosure S ⊆ T := by
  intro q h
  obtain ⟨p,hp,path⟩ := A.mem_epsilonClosure.mp h
  have seeded := sub hp
  clear h hp
  generalize eq : ([] : List α) = w at path
  induction path with
  | nil => exact seeded
  | silent edge _ ih => exact ih (closed _ seeded _ edge) eq
  | letter => contradiction

theorem epsilonClosure_idem (S : Finset Q) : A.epsilonClosure (A.epsilonClosure S) = A.epsilonClosure S :=
  Finset.Subset.antisymm
    (A.epsilonClosure_least (Finset.Subset.refl _) (A.epsilonClosure_closed S))
    (A.subset_epsilonClosure _)

@[simp] theorem epsilonClosure_empty : A.epsilonClosure ∅ = ∅ :=
  Finset.Subset.antisymm (A.epsilonClosure_least (Finset.Subset.refl _) (by simp [EpsilonClosed]))
    (Finset.empty_subset _)

variable [DecidableEq α]

def move (S : Finset Q) (a : α) : Finset Q :=
  (A.labeled.filter (fun e => e.1 ∈ S ∧ e.2.1 = a)).image (fun e => e.2.2)

theorem mem_move {S : Finset Q} {a : α} {q : Q} :
    q ∈ A.move S a ↔ ∃ p ∈ S, (p,a,q) ∈ A.labeled := by
  simp only [move, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨p,b,r⟩,⟨edge,hp,eq⟩,dest⟩
    change b = a at eq
    change r = q at dest
    subst b
    subst r
    exact ⟨p,hp,edge⟩
  · rintro ⟨p,hp,edge⟩
    exact ⟨(p,a,q),⟨edge,hp,rfl⟩,rfl⟩

def subsetStep (S : Finset Q) (a : α) : Finset Q := A.epsilonClosure (A.move S a)

theorem mem_subsetStep {S : Finset Q} {a : α} {q : Q} (closed : A.EpsilonClosed S) :
    q ∈ A.subsetStep S a ↔ ∃ p ∈ S, A.toTraceGraph.Path p [a] q := by
  rw [subsetStep, mem_epsilonClosure]
  constructor
  · rintro ⟨r,move,after⟩
    obtain ⟨p,hp,edge⟩ := A.mem_move.mp move
    exact ⟨p,hp,.letter edge after⟩
  · rintro ⟨p,hp,path⟩
    obtain ⟨r,s,before,edge,after⟩ := path.singleton
    have hr : r ∈ S := A.epsilonClosure_least (Finset.Subset.refl _) closed
      (A.mem_epsilonClosure.mpr ⟨p,hp,before⟩)
    exact ⟨s,A.mem_move.mpr ⟨r,hr,edge⟩,after⟩

def runSubsets (S : Finset Q) (w : List α) : Finset Q := w.foldl A.subsetStep S

theorem mem_runSubsets {S : Finset Q} {w : List α} {q : Q} (closed : A.EpsilonClosed S) :
    q ∈ A.runSubsets S w ↔ ∃ p ∈ S, A.toTraceGraph.Path p w q := by
  induction w generalizing S with
  | nil =>
    change q ∈ S ↔ _
    constructor
    · exact fun h => ⟨q,h,.nil _⟩
    · rintro ⟨p,hp,path⟩
      exact A.epsilonClosure_least (Finset.Subset.refl _) closed (A.mem_epsilonClosure.mpr ⟨p,hp,path⟩)
  | cons a w ih =>
    change q ∈ A.runSubsets (A.subsetStep S a) w ↔ _
    rw [ih (S := A.subsetStep S a) (A.epsilonClosure_closed _)]
    constructor
    · rintro ⟨r,hr,last⟩
      obtain ⟨p,hp,first⟩ := (A.mem_subsetStep closed).mp hr
      exact ⟨p,hp,first.append last⟩
    · rintro ⟨p,hp,path⟩
      have path' : A.toTraceGraph.Path p ([a] ++ w) q := path
      obtain ⟨r,first,last⟩ := path'.split
      exact ⟨r,(A.mem_subsetStep closed).mpr ⟨p,hp,first⟩,last⟩

def subsetStart : Finset Q := A.epsilonClosure A.start

def subsetAccept (S : Finset Q) : Bool := decide (∃ q ∈ S, q ∈ A.accept)

def acceptsSubset (w : List α) : Bool := A.subsetAccept (A.runSubsets A.subsetStart w)

theorem acceptsSubset_correct (w : List α) : A.acceptsSubset w = true ↔ w ∈ A.language := by
  rw [acceptsSubset, subsetAccept, decide_eq_true_eq, mem_language]
  constructor
  · rintro ⟨q,hq,accepted⟩
    obtain ⟨r,hr,run⟩ := (A.mem_runSubsets (A.epsilonClosure_closed _)).mp hq
    obtain ⟨p,hp,first⟩ := A.mem_epsilonClosure.mp hr
    exact ⟨p,hp,q,accepted,first.append run⟩
  · rintro ⟨p,hp,q,hq,run⟩
    exact ⟨q,(A.mem_runSubsets (A.epsilonClosure_closed _)).mpr ⟨p,A.subset_epsilonClosure _ hp,run⟩,hq⟩

def alphabetSupport : Finset α := A.labeled.image (fun e => e.2.1)

theorem subsetStep_absent (S : Finset Q) {a : α} (absent : a ∉ A.alphabetSupport) :
    A.subsetStep S a = ∅ := by
  have noMove : A.move S a = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro q h
    obtain ⟨p,_,edge⟩ := A.mem_move.mp h
    exact absent (Finset.mem_image.mpr ⟨(p,a,q),edge,rfl⟩)
  rw [subsetStep,noMove,epsilonClosure_empty]

@[simp] theorem subsetStep_empty (a : α) : A.subsetStep ∅ a = ∅ := by
  have noMove : A.move ∅ a = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro q h
    obtain ⟨p,hp,_⟩ := A.mem_move.mp h
    exact Finset.not_mem_empty p hp
  rw [subsetStep,noMove,epsilonClosure_empty]

end StacKATLean.PushPop.TraceNFA
