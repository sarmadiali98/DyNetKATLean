import Mathlib.Computability.EpsilonNFA
import StacKATLean.PushPop.Language

namespace StacKATLean.PushPop

/-- Finite transition tables, with epsilon stored separately from letters. -/
structure TraceGraph (α Q : Type) where
  epsilon : Finset (Q × Q)
  labeled : Finset (Q × α × Q)

/-- State finiteness is supplied by the state type, independently of the alphabet. -/
structure TraceNFA (α Q : Type) [Fintype Q] [DecidableEq Q] extends TraceGraph α Q where
  start : Finset Q
  accept : Finset Q

namespace TraceGraph

variable {α Q R : Type} (G : TraceGraph α Q)

def step (q : Q) : Option α → Set Q
  | none => {r | (q, r) ∈ G.epsilon}
  | some a => {r | (q, a, r) ∈ G.labeled}

/-- A finite traversal indexed by its visible word. -/
inductive Path : Q → List α → Q → Prop
  | nil (q) : Path q [] q
  | silent {p q r w} : (p, q) ∈ G.epsilon → Path q w r → Path p w r
  | letter {p q r a w} : (p, a, q) ∈ G.labeled → Path q w r → Path p (a :: w) r

variable {G} {p q r : Q} {u v : List α}

theorem Path.append (first : G.Path p u q) (last : G.Path q v r) :
    G.Path p (u ++ v) r := by
  induction first with
  | nil => exact last
  | silent edge _ ih => exact .silent edge (ih last)
  | letter edge _ ih => exact .letter edge (ih last)

theorem Path.split (path : G.Path p (u ++ v) r) :
    ∃ q, G.Path p u q ∧ G.Path q v r := by
  generalize eq : u ++ v = w at path
  induction path generalizing u with
  | nil p =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp eq
    exact ⟨p, .nil _, .nil _⟩
  | @silent p q r w edge _ ih =>
    obtain ⟨m, left, right⟩ := ih eq
    exact ⟨m, .silent edge left, right⟩
  | @letter p q r a w edge rest ih =>
    cases u with
    | nil =>
      simp only [List.nil_append] at eq
      subst v
      exact ⟨p, .nil _, .letter edge rest⟩
    | cons b u =>
      have ⟨heads, tails⟩ := List.cons.inj (show b :: (u ++ v) = a :: w from eq)
      subst a
      obtain ⟨m, left, right⟩ := ih tails
      exact ⟨m, .letter edge left, right⟩

theorem once {a : α} (edge : (p, a, q) ∈ G.labeled) : G.Path p [a] q :=
  .letter edge (.nil q)

theorem skip (edge : (p, q) ∈ G.epsilon) : G.Path p [] q :=
  .silent edge (.nil q)

/-- Map a path along any state map respecting the transition tables. -/
theorem Path.map {H : TraceGraph α R} (f : Q → R)
    (eps : ∀ {p q}, (p, q) ∈ G.epsilon → (f p, f q) ∈ H.epsilon)
    (lab : ∀ {p a q}, (p, a, q) ∈ G.labeled → (f p, a, f q) ∈ H.labeled)
    (path : G.Path p u q) : H.Path (f p) u (f q) := by
  induction path with
  | nil => exact .nil _
  | silent edge _ ih => exact .silent (eps edge) ih
  | letter edge _ ih => exact .letter (lab edge) ih

/-- A one-letter path consists of a labeled edge surrounded by silent paths. -/
theorem Path.singleton {G : TraceGraph α Q} {p q : Q} {a : α}
    (path : G.Path p [a] q) :
    ∃ r s, G.Path p [] r ∧ (r,a,s) ∈ G.labeled ∧ G.Path s [] q := by
  generalize eq : [a] = w at path
  induction path with
  | nil => contradiction
  | silent edge _ ih =>
    obtain ⟨r,s,first,letter,last⟩ := ih eq
    exact ⟨r,s,.silent edge first,letter,last⟩
  | @letter p r q b w edge rest ih =>
    obtain ⟨heads, tails⟩ := List.cons.inj eq
    subst b
    subst w
    exact ⟨p,r,.nil _,edge,rest⟩

end TraceGraph

namespace TraceNFA

variable {α Q : Type} [Fintype Q] [DecidableEq Q] (A : TraceNFA α Q)

def toMathlib : εNFA α Q where
  step := A.toTraceGraph.step
  start := A.start
  accept := A.accept

def language : Language α := A.toMathlib.accepts

theorem path_iff_mathlib {p q : Q} {w : List α} :
    A.toTraceGraph.Path p w q ↔
      ∃ labels, labels.reduceOption = w ∧ A.toMathlib.IsPath p q labels := by
  constructor
  · intro path
    induction path with
    | nil => exact ⟨[], rfl, .nil _⟩
    | silent edge _ ih =>
      obtain ⟨labels, rfl, path⟩ := ih
      exact ⟨none :: labels, rfl, .cons _ _ _ _ _ edge path⟩
    | letter edge _ ih =>
      obtain ⟨labels, rfl, path⟩ := ih
      exact ⟨some _ :: labels, rfl, .cons _ _ _ _ _ edge path⟩
  · rintro ⟨labels, rfl, path⟩
    induction path with
    | nil => exact .nil _
    | cons t s u a labels edge _ ih =>
      cases a with
      | none => exact .silent edge ih
      | some a => exact .letter edge ih

theorem mem_language {w : List α} :
    w ∈ A.language ↔ ∃ p ∈ A.start, ∃ q ∈ A.accept, A.toTraceGraph.Path p w q := by
  change w ∈ A.toMathlib.accepts ↔ _
  rw [εNFA.mem_accepts_iff_exists_path]
  constructor
  · rintro ⟨p, q, labels, hp, hq, eq, path⟩
    exact ⟨p, hp, q, hq, A.path_iff_mathlib.mpr ⟨labels, eq, path⟩⟩
  · rintro ⟨p, hp, q, hq, path⟩
    obtain ⟨labels, eq, path⟩ := A.path_iff_mathlib.mp path
    exact ⟨p, q, labels, hp, hq, eq, path⟩

end TraceNFA

end StacKATLean.PushPop
