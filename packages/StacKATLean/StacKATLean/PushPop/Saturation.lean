import Mathlib.Data.Fintype.Prod
import StacKATLean.PushPop.TraceNFA

namespace StacKATLean.PushPop

variable {Symbol Q : Type} [DecidableEq Symbol] [Fintype Q] [DecidableEq Q]

private def transEdges (E : Finset (Q × Q)) : Finset (Q × Q) :=
  E.biUnion fun e => (E.filter fun f => f.1 = e.2).image fun f => (e.1, f.2)

private def matchingEdges (G : TraceGraph (TraceOp Symbol) Q) (E : Finset (Q × Q)) :
    Finset (Q × Q) :=
  G.labeled.biUnion fun push =>
    match push.2.1 with
    | .pop _ => ∅
    | .push v =>
      (E.filter fun mid => mid.1 = push.2.2).biUnion fun mid =>
        (G.labeled.filter fun pop => pop.1 = mid.2 ∧ pop.2.1 = .pop v).image
          fun pop => (push.1, pop.2.2)

/-- One simultaneous round of Figure 3, joining existing transition tables. -/
def epsilonRound (G : TraceGraph (TraceOp Symbol) Q) (E : Finset (Q × Q)) :
    Finset (Q × Q) :=
  E ∪ ((Finset.univ.image fun q => (q,q)) ∪ (transEdges E ∪ matchingEdges G E))

omit [Fintype Q] in
private theorem mem_transEdges (E : Finset (Q × Q)) (p s : Q) :
    (p,s) ∈ transEdges E ↔ ∃ q, (p,q) ∈ E ∧ (q,s) ∈ E := by
  simp only [transEdges, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a,b⟩, left, ⟨c,d⟩, ⟨right, middle⟩, ends⟩
    change c = b at middle
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,d) = (p,s) from ends)
    exact ⟨b,left,middle ▸ right⟩
  · rintro ⟨q,left,right⟩
    exact ⟨(p,q),left,(q,s),⟨right,rfl⟩,rfl⟩

omit [Fintype Q] in
private theorem mem_matchingEdges (G : TraceGraph (TraceOp Symbol) Q)
    (E : Finset (Q × Q)) (p s : Q) :
    (p,s) ∈ matchingEdges G E ↔
      ∃ v q r, (p,.push v,q) ∈ G.labeled ∧ (q,r) ∈ E ∧ (r,.pop v,s) ∈ G.labeled := by
  simp only [matchingEdges, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨a, op, b⟩, hp, mem⟩
    cases op with
    | pop v => exact (Finset.not_mem_empty _ mem).elim
    | push v =>
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at mem
      obtain ⟨⟨c,d⟩, ⟨mid, eq⟩, ⟨e, op, f⟩, ⟨last, he, hop⟩, ends⟩ := mem
      change c = b at eq
      change e = d at he
      change op = .pop v at hop
      subst c
      subst e
      subst op
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,f) = (p,s) from ends)
      exact ⟨v,b,d,hp,mid,last⟩
  · rintro ⟨v,q,r,hp,mid,last⟩
    refine ⟨(p,.push v,q), hp, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨(q,r), Finset.mem_filter.mpr ⟨mid,rfl⟩,
      Finset.mem_image.mpr ⟨(r,.pop v,s), Finset.mem_filter.mpr ⟨last,rfl,rfl⟩,rfl⟩⟩

theorem mem_epsilonRound (G : TraceGraph (TraceOp Symbol) Q) (E : Finset (Q × Q)) (p s : Q) :
    (p,s) ∈ epsilonRound G E ↔ (p,s) ∈ E ∨ p = s ∨
      (∃ q, (p,q) ∈ E ∧ (q,s) ∈ E) ∨
      (∃ v q r, (p,.push v,q) ∈ G.labeled ∧ (q,r) ∈ E ∧ (r,.pop v,s) ∈ G.labeled) := by
  simp only [epsilonRound, Finset.mem_union, mem_transEdges, mem_matchingEdges,
    Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  simp
theorem subset_epsilonRound (G : TraceGraph (TraceOp Symbol) Q) (E : Finset (Q × Q)) :
    E ⊆ epsilonRound G E := fun _ h => Finset.mem_union_left _ h

theorem epsilonRound_mono (G : TraceGraph (TraceOp Symbol) Q) :
    Monotone (epsilonRound G) := by
  intro E F sub
  rintro ⟨p,s⟩ h
  rw [mem_epsilonRound] at h ⊢
  rcases h with old | same | ⟨q,left,right⟩ | ⟨v,q,r,push,mid,pop⟩
  · exact Or.inl (sub old)
  · exact Or.inr (Or.inl same)
  · exact Or.inr (Or.inr (Or.inl ⟨q,sub left,sub right⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨v,q,r,push,sub mid,pop⟩))

theorem epsilonRound_card_lt (G : TraceGraph (TraceOp Symbol) Q) (E : Finset (Q × Q))
    (fresh : epsilonRound G E ≠ E) : E.card < (epsilonRound G E).card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_epsilonRound G E, Ne.symm fresh⟩)

private def missing (E : Finset (Q × Q)) : Nat := Fintype.card (Q × Q) - E.card

private theorem missing_decreases (G : TraceGraph (TraceOp Symbol) Q) (E : Finset (Q × Q))
    (fresh : epsilonRound G E ≠ E) : missing (epsilonRound G E) < missing E := by
  have grows := epsilonRound_card_lt G E fresh
  have bound := (epsilonRound G E).card_le_univ
  unfold missing
  omega

/-- Iterate until the tables agree. A changing round uses up at least one
of the finitely many missing state pairs. -/
def saturateEpsilon (G : TraceGraph (TraceOp Symbol) Q) (E : Finset (Q × Q)) :
    Finset (Q × Q) :=
  if epsilonRound G E = E then E else saturateEpsilon G (epsilonRound G E)
termination_by missing E
decreasing_by exact missing_decreases G E ‹_›

theorem saturateEpsilon_invariant (G : TraceGraph (TraceOp Symbol) Q)
    (P : Finset (Q × Q) → Prop) (preserve : ∀ E, P E → P (epsilonRound G E))
    (E : Finset (Q × Q)) (h : P E) :
    epsilonRound G (saturateEpsilon G E) = saturateEpsilon G E ∧ P (saturateEpsilon G E) := by
  rw [saturateEpsilon]
  split
  · next stable => exact ⟨stable, h⟩
  · exact saturateEpsilon_invariant G P preserve _ (preserve E h)
termination_by missing E
decreasing_by exact missing_decreases G E ‹_›

theorem saturateEpsilon_fixed (G : TraceGraph (TraceOp Symbol) Q) (E : Finset (Q × Q)) :
    epsilonRound G (saturateEpsilon G E) = saturateEpsilon G E :=
  (saturateEpsilon_invariant G (fun _ => True) (fun _ _ => trivial) E trivial).1

theorem subset_saturateEpsilon (G : TraceGraph (TraceOp Symbol) Q) (E : Finset (Q × Q)) :
    E ⊆ saturateEpsilon G E :=
  (saturateEpsilon_invariant G (E ⊆ ·)
    (fun F sub => sub.trans (subset_epsilonRound G F)) E (Finset.Subset.refl _)).2

theorem saturateEpsilon_least (G : TraceGraph (TraceOp Symbol) Q) {E F : Finset (Q × Q)}
    (sub : E ⊆ F) (fixed : epsilonRound G F = F) :
    saturateEpsilon G E ⊆ F :=
  (saturateEpsilon_invariant G (· ⊆ F)
    (fun _ h => fixed ▸ epsilonRound_mono G h) E sub).2

theorem saturateEpsilon_idem (G : TraceGraph (TraceOp Symbol) Q) (E : Finset (Q × Q)) :
    saturateEpsilon G (saturateEpsilon G E) = saturateEpsilon G E := by
  conv_lhs => rw [saturateEpsilon]
  simp only [saturateEpsilon_fixed, if_true]

def pushpopAutomaton (A : TraceNFA (TraceOp Symbol) Q) : TraceNFA (TraceOp Symbol) Q :=
  { A with epsilon := saturateEpsilon A.toTraceGraph A.epsilon }

theorem epsilon_refl (A : TraceNFA (TraceOp Symbol) Q) (p : Q) :
    (p,p) ∈ (pushpopAutomaton A).epsilon := by
  change (p,p) ∈ saturateEpsilon A.toTraceGraph A.epsilon
  rw [← saturateEpsilon_fixed A.toTraceGraph A.epsilon, mem_epsilonRound]
  exact Or.inr (Or.inl rfl)

theorem epsilon_trans (A : TraceNFA (TraceOp Symbol) Q) {p q r : Q}
    (left : (p,q) ∈ (pushpopAutomaton A).epsilon)
    (right : (q,r) ∈ (pushpopAutomaton A).epsilon) :
    (p,r) ∈ (pushpopAutomaton A).epsilon := by
  change (p,r) ∈ saturateEpsilon A.toTraceGraph A.epsilon
  rw [← saturateEpsilon_fixed A.toTraceGraph A.epsilon, mem_epsilonRound]
  exact Or.inr (Or.inr (Or.inl ⟨q,left,right⟩))

theorem epsilon_shortcut (A : TraceNFA (TraceOp Symbol) Q) {p q r s : Q} {v : Symbol}
    (push : (p,.push v,q) ∈ A.labeled) (mid : (q,r) ∈ (pushpopAutomaton A).epsilon)
    (pop : (r,.pop v,s) ∈ A.labeled) : (p,s) ∈ (pushpopAutomaton A).epsilon := by
  change (p,s) ∈ saturateEpsilon A.toTraceGraph A.epsilon
  rw [← saturateEpsilon_fixed A.toTraceGraph A.epsilon, mem_epsilonRound]
  exact Or.inr (Or.inr (Or.inr ⟨v,q,r,push,mid,pop⟩))

@[simp] theorem pushpopAutomaton_idem (A : TraceNFA (TraceOp Symbol) Q) :
    pushpopAutomaton (pushpopAutomaton A) = pushpopAutomaton A := by
  have sameRound : epsilonRound (pushpopAutomaton A).toTraceGraph = epsilonRound A.toTraceGraph := rfl
  have stable : epsilonRound (pushpopAutomaton A).toTraceGraph (pushpopAutomaton A).epsilon =
      (pushpopAutomaton A).epsilon := by
    rw [sameRound]
    exact saturateEpsilon_fixed _ _
  have eq : saturateEpsilon (pushpopAutomaton A).toTraceGraph (pushpopAutomaton A).epsilon =
      (pushpopAutomaton A).epsilon := by
    rw [saturateEpsilon, if_pos stable]
  exact congrArg (fun E => { pushpopAutomaton A with epsilon := E }) eq

theorem empty_path_edge (A : TraceNFA (TraceOp Symbol) Q) {p q : Q}
    (path : (pushpopAutomaton A).toTraceGraph.Path p [] q) :
    (p,q) ∈ (pushpopAutomaton A).epsilon := by
  generalize eq : ([] : Word Symbol) = w at path
  induction path with
  | nil p => exact epsilon_refl A p
  | silent edge _ ih => exact epsilon_trans A edge (ih eq)
  | letter => contradiction


private def silentPred (G : TraceGraph (TraceOp Symbol) Q) (states : Finset Q) : Finset Q :=
  (G.epsilon.filter fun e => e.2 ∈ states).image Prod.fst

private def letterPred (G : TraceGraph (TraceOp Symbol) Q) (a : TraceOp Symbol)
    (states : Finset Q) : Finset Q :=
  (G.labeled.filter fun e => e.2.1 = a ∧ e.2.2 ∈ states).image Prod.fst

omit [Fintype Q] [DecidableEq Symbol] in
private theorem mem_silentPred (G : TraceGraph (TraceOp Symbol) Q) (states : Finset Q) (p : Q) :
    p ∈ silentPred G states ↔ ∃ r, (p,r) ∈ G.epsilon ∧ r ∈ states := by
  simp only [silentPred, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨q,r⟩, ⟨edge, mem⟩, eq⟩
    change q = p at eq
    subst q
    exact ⟨r,edge,mem⟩
  · rintro ⟨r,edge,mem⟩
    exact ⟨(p,r),⟨edge,mem⟩,rfl⟩

omit [Fintype Q] in
private theorem mem_letterPred (G : TraceGraph (TraceOp Symbol) Q) (a : TraceOp Symbol)
    (states : Finset Q) (p : Q) :
    p ∈ letterPred G a states ↔ ∃ r, (p,a,r) ∈ G.labeled ∧ r ∈ states := by
  simp only [letterPred, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨q,b,r⟩, ⟨edge, eqLetter, mem⟩, eq⟩
    change q = p at eq
    change b = a at eqLetter
    subst q
    subst b
    exact ⟨r,edge,mem⟩
  · rintro ⟨r,edge,mem⟩
    exact ⟨(p,a,r),⟨edge,rfl,mem⟩,rfl⟩

/-- Work backwards from the accepting set. Each layer computes the
possible starting states once, using the already closed epsilon table. -/
private def runClosed (G : TraceGraph (TraceOp Symbol) Q) (accept : Finset Q) :
    Word Symbol → Finset Q
  | [] => silentPred G accept
  | a :: w => silentPred G (letterPred G a (runClosed G accept w))

private theorem mem_runClosed (A : TraceNFA (TraceOp Symbol) Q) (p : Q) (w : Word Symbol) :
    p ∈ runClosed (pushpopAutomaton A).toTraceGraph A.accept w ↔
      ∃ r ∈ A.accept, (pushpopAutomaton A).toTraceGraph.Path p w r := by
  induction w generalizing p with
  | nil =>
    simp only [runClosed, mem_silentPred]
    exact ⟨fun ⟨r,e,h⟩ => ⟨r,h,TraceGraph.skip e⟩,
      fun ⟨r,h,path⟩ => ⟨r,empty_path_edge A path,h⟩⟩
  | cons a w ih =>
    simp only [runClosed, mem_silentPred, mem_letterPred]
    constructor
    · rintro ⟨s,eps,t,edge,mem⟩
      obtain ⟨r, hr, path⟩ := (ih t).mp mem
      exact ⟨r,hr,.silent eps (.letter edge path)⟩
    · rintro ⟨r,hr,path⟩
      have splitWord : (pushpopAutomaton A).toTraceGraph.Path p ([a] ++ w) r := path
      obtain ⟨m,first,last⟩ := splitWord.split
      obtain ⟨s,t,before,edge,after⟩ := first.singleton
      exact ⟨s,empty_path_edge A before,t,edge,(ih t).mpr ⟨r,hr,after.append last⟩⟩

/-- Executable word membership after push-pop saturation. -/
def acceptsPushpop (A : TraceNFA (TraceOp Symbol) Q) (w : Word Symbol) : Bool :=
  let states := runClosed (pushpopAutomaton A).toTraceGraph A.accept w
  decide (∃ p ∈ A.start, p ∈ states)

theorem acceptsPushpop_iff (A : TraceNFA (TraceOp Symbol) Q) (w : Word Symbol) :
    acceptsPushpop A w = true ↔ w ∈ (pushpopAutomaton A).language := by
  simp only [acceptsPushpop, decide_eq_true_eq, mem_runClosed, TraceNFA.mem_language]
  rfl

end StacKATLean.PushPop
