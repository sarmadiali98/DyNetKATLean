import StacKATLean.PushPop.ZipWords

namespace StacKATLean.PushPop

abbrev ZipState (Q : Type) := Option Q × Option Q

variable {Q Symbol : Type} [Fintype Q] [DecidableEq Q] [DecidableEq Symbol]

namespace ZipAutomaton

/-- Figure 6 silent rules. Quantifying over the optional spectator
combines rules 8–9 and 10–11 without a separate done case. -/
inductive Silent (A : TraceNFA (TraceOp Symbol) Q) : ZipState Q → ZipState Q → Prop
  | start {p : Q} (s : Option Q) : p ∈ A.start → Silent A (some p,s) (none,s)
  | finish {q : Q} (s : Option Q) : q ∈ A.accept → Silent A (s,some q) (s,none)
  | backward {p q : Q} (s : Option Q) : (p,q) ∈ A.epsilon → Silent A (some q,s) (some p,s)
  | forward {p q : Q} (s : Option Q) : (p,q) ∈ A.epsilon → Silent A (s,some p) (s,some q)

/-- Figure 6 visible rules. Each one-sided move requires its other side
to be done already. -/
inductive Visible (A : TraceNFA (TraceOp Symbol) Q) :
    ZipState Q → ZipLetter Symbol → ZipState Q → Prop
  | pair {p p' q q' a b} : (p,.pop a,p') ∈ A.labeled → (q,.push b,q') ∈ A.labeled →
      Visible A (some p',some q) (.paired a b) (some p,some q')
  | pop {p q a} : (p,.pop a,q) ∈ A.labeled → Visible A (some q,none) (.popOnly a) (some p,none)
  | push {p q a} : (p,.push a,q) ∈ A.labeled → Visible A (none,some p) (.pushOnly a) (none,some q)

private def silentTable (A : TraceNFA (TraceOp Symbol) Q) :
    Finset (ZipState Q × ZipState Q) :=
  ((A.start.product Finset.univ).image fun (p,s) => ((some p,s),(none,s))) ∪
  ((A.accept.product Finset.univ).image fun (q,s) => ((s,some q),(s,none))) ∪
  ((A.epsilon.product Finset.univ).image fun ((p,q),s) => ((some q,s),(some p,s))) ∪
  ((A.epsilon.product Finset.univ).image fun ((p,q),s) => ((s,some p),(s,some q)))

private def popEdges (A : TraceNFA (TraceOp Symbol) Q) : Finset (Q × Symbol × Q) :=
  A.labeled.biUnion fun (p,op,q) => match op with
    | .pop v => {(p,v,q)}
    | .push _ => ∅

private def pushEdges (A : TraceNFA (TraceOp Symbol) Q) : Finset (Q × Symbol × Q) :=
  A.labeled.biUnion fun (p,op,q) => match op with
    | .push v => {(p,v,q)}
    | .pop _ => ∅

private theorem mem_popEdges (A : TraceNFA (TraceOp Symbol) Q) (p q : Q) (v : Symbol) :
    (p,v,q) ∈ popEdges A ↔ (p,.pop v,q) ∈ A.labeled := by
  simp only [popEdges, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨x,op,y⟩,edge,h⟩
    cases op with
    | push a => exact (Finset.not_mem_empty _ h).elim
    | pop a =>
      have eq := Finset.mem_singleton.mp h
      have ⟨eqX,eqTail⟩ := Prod.mk.inj eq
      have ⟨eqV,eqY⟩ := Prod.mk.inj eqTail
      subst p; subst v; subst q
      exact edge
  · intro h
    exact ⟨(p,.pop v,q),h,Finset.mem_singleton_self _⟩

private theorem mem_pushEdges (A : TraceNFA (TraceOp Symbol) Q) (p q : Q) (v : Symbol) :
    (p,v,q) ∈ pushEdges A ↔ (p,.push v,q) ∈ A.labeled := by
  simp only [pushEdges, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨x,op,y⟩,edge,h⟩
    cases op with
    | pop a => exact (Finset.not_mem_empty _ h).elim
    | push a =>
      have eq := Finset.mem_singleton.mp h
      have ⟨eqX,eqTail⟩ := Prod.mk.inj eq
      have ⟨eqV,eqY⟩ := Prod.mk.inj eqTail
      subst p; subst v; subst q
      exact edge
  · intro h
    exact ⟨(p,.push v,q),h,Finset.mem_singleton_self _⟩

private def visibleTable (A : TraceNFA (TraceOp Symbol) Q) :
    Finset (ZipState Q × ZipLetter Symbol × ZipState Q) :=
  let pops := popEdges A
  let pushes := pushEdges A
  ((pops.product pushes).image fun ((p,a,p'),(q,b,q')) =>
    ((some p',some q), .paired a b, (some p,some q'))) ∪
  (pops.image fun (p,a,q) => ((some q,none), .popOnly a, (some p,none))) ∪
  (pushes.image fun (p,a,q) => ((none,some p), .pushOnly a, (none,some q)))

end ZipAutomaton

/-- Figure 6 on the finite state space of two optional source states. -/
def zipAutomaton (A : TraceNFA (TraceOp Symbol) Q) : TraceNFA (ZipLetter Symbol) (ZipState Q) where
  start := Finset.univ.image fun q => (some q,some q)
  accept := {(none,none)}
  epsilon := ZipAutomaton.silentTable A
  labeled := ZipAutomaton.visibleTable A

namespace ZipAutomaton

theorem mem_start (A : TraceNFA (TraceOp Symbol) Q) (s : ZipState Q) :
    s ∈ (zipAutomaton A).start ↔ ∃ q, (some q,some q) = s := by
  simp [zipAutomaton, Finset.mem_image]

theorem mem_accept (A : TraceNFA (TraceOp Symbol) Q) (s : ZipState Q) :
    s ∈ (zipAutomaton A).accept ↔ s = (none,none) := Finset.mem_singleton

omit [DecidableEq Symbol] in
private theorem mem_silentTable (A : TraceNFA (TraceOp Symbol) Q) (e : ZipState Q × ZipState Q) :
    e ∈ silentTable A ↔ Silent A e.1 e.2 := by
  simp only [silentTable, Finset.mem_union, Finset.mem_image, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_univ, and_true]
  constructor
  · rintro (((⟨⟨p,s⟩,h,rfl⟩ | ⟨⟨q,s⟩,h,rfl⟩) | ⟨⟨⟨p,q⟩,s⟩,h,rfl⟩) |
      ⟨⟨⟨p,q⟩,s⟩,h,rfl⟩)
    · exact .start s h
    · exact .finish s h
    · exact .backward s h
    · exact .forward s h
  · rcases e with ⟨s,t⟩
    intro edge
    cases edge with
    | @start p s h => exact Or.inl (Or.inl (Or.inl ⟨(p,s),h,rfl⟩))
    | @finish q s h => exact Or.inl (Or.inl (Or.inr ⟨(q,s),h,rfl⟩))
    | @backward p q s h => exact Or.inl (Or.inr ⟨((p,q),s),h,rfl⟩)
    | @forward p q s h => exact Or.inr ⟨((p,q),s),h,rfl⟩

theorem mem_epsilon (A : TraceNFA (TraceOp Symbol) Q) (s t : ZipState Q) :
    (s,t) ∈ (zipAutomaton A).epsilon ↔ Silent A s t := mem_silentTable A (s,t)

private theorem mem_visibleTable (A : TraceNFA (TraceOp Symbol) Q)
    (e : ZipState Q × ZipLetter Symbol × ZipState Q) :
    e ∈ visibleTable A ↔ Visible A e.1 e.2.1 e.2.2 := by
  simp only [visibleTable, Finset.mem_union, Finset.mem_image, Finset.product_eq_sprod, Finset.mem_product]
  constructor
  · rintro ((⟨⟨⟨p,a,p'⟩,⟨q,b,q'⟩⟩,⟨left,right⟩,rfl⟩ | ⟨⟨p,a,q⟩,h,rfl⟩) |
      ⟨⟨p,a,q⟩,h,rfl⟩)
    · exact .pair ((mem_popEdges A _ _ _).mp left) ((mem_pushEdges A _ _ _).mp right)
    · exact .pop ((mem_popEdges A _ _ _).mp h)
    · exact .push ((mem_pushEdges A _ _ _).mp h)
  · rcases e with ⟨s,a,t⟩
    intro edge
    cases edge with
    | @pair p p' q q' a b left right =>
      exact Or.inl (Or.inl ⟨((p,a,p'),(q,b,q')), ⟨(mem_popEdges A _ _ _).mpr left,
        (mem_pushEdges A _ _ _).mpr right⟩, rfl⟩)
    | @pop p q a h => exact Or.inl (Or.inr ⟨(p,a,q),(mem_popEdges A _ _ _).mpr h,rfl⟩)
    | @push p q a h => exact Or.inr ⟨(p,a,q),(mem_pushEdges A _ _ _).mpr h,rfl⟩

theorem mem_labeled (A : TraceNFA (TraceOp Symbol) Q) (s : ZipState Q) (a : ZipLetter Symbol)
    (t : ZipState Q) : (s,a,t) ∈ (zipAutomaton A).labeled ↔ Visible A s a t :=
  mem_visibleTable A (s,a,t)

end ZipAutomaton

end StacKATLean.PushPop
