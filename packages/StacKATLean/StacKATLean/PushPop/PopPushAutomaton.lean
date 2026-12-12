import StacKATLean.PushPop.PopPush
import StacKATLean.PushPop.Zipping

namespace StacKATLean.PushPop

open TraceGraph

variable {Symbol Q : Type} [Fintype Symbol] [DecidableEq Symbol]

private def matchingLoops [DecidableEq Q] (q : Q) : Finset (Q × ZipLetter Symbol × Q) :=
  Finset.univ.image fun v : Symbol => (q,matchingLetter v,q)

private theorem mem_matchingLoops [DecidableEq Q] (q : Q) (edge : Q × ZipLetter Symbol × Q) :
    edge ∈ matchingLoops q ↔ ∃ v, (q,matchingLetter v,q) = edge := by
  simp [matchingLoops, Finset.mem_image]

/-- Every value of the finite domain contributes a loop, whether or not
that value occurs in a source automaton. -/
def matchingStarNFA : TraceNFA (ZipLetter Symbol) Unit where
  start := {()}
  accept := {()}
  epsilon := ∅
  labeled := matchingLoops ()

theorem matchingStarNFA_correct : (matchingStarNFA (Symbol := Symbol)).language = matchingStar := by
  apply Language.ext
  intro w
  rw [TraceNFA.mem_language, mem_matchingStar_iff_all]
  constructor
  · rintro ⟨p,hp,q,hq,path⟩
    clear hp hq
    induction path with
    | nil => simp
    | silent edge _ _ => exact (Finset.not_mem_empty _ edge).elim
    | @letter p q r a w edge _ ih =>
      obtain ⟨v,eq⟩ := (mem_matchingLoops () _).mp edge
      have letter : a = matchingLetter v := (congrArg (fun e => e.2.1) eq).symm
      exact List.forall_mem_cons.mpr ⟨⟨v,letter⟩,ih⟩
  · intro all
    refine ⟨(),Finset.mem_singleton_self _,(),Finset.mem_singleton_self _,?_⟩
    induction w with
    | nil => exact .nil _
    | cons a rest ih =>
      obtain ⟨⟨v,rfl⟩,each⟩ := List.forall_mem_cons.mp all
      exact .letter ((mem_matchingLoops () _).mpr ⟨v,rfl⟩) (ih each)

theorem matchingStarNFA_accepts_iff (w : ZipWord Symbol) :
    w ∈ (matchingStarNFA (Symbol := Symbol)).language ↔ ∀ a ∈ w, ∃ v, a = matchingLetter v := by
  rw [matchingStarNFA_correct, mem_matchingStar_iff_all]

section Prefix

variable [Fintype Q] [DecidableEq Q]

/-- Add a fresh matching-star state and one-way epsilon edges into the
original initial set. Source edges and finals stay in the right summand. -/
def prependMatchingStar (B : TraceNFA (ZipLetter Symbol) Q) : TraceNFA (ZipLetter Symbol) (Unit ⊕ Q) where
  start := {.inl ()}
  accept := B.accept.image Sum.inr
  epsilon := (B.start.image fun q => (Sum.inl (), Sum.inr q)) ∪
    (B.epsilon.image fun (p,q) => (Sum.inr p,Sum.inr q))
  labeled := matchingLoops (.inl ()) ∪
    (B.labeled.image fun (p,a,q) => (Sum.inr p,a,Sum.inr q))

private inductive PrefixSilent (B : TraceNFA (ZipLetter Symbol) Q) :
    Unit ⊕ Q → Unit ⊕ Q → Prop
  | enter {q : Q} : q ∈ B.start → PrefixSilent B (.inl ()) (.inr q)
  | copy {p q : Q} : (p,q) ∈ B.epsilon → PrefixSilent B (.inr p) (.inr q)

private inductive PrefixLetter (B : TraceNFA (ZipLetter Symbol) Q) :
    Unit ⊕ Q → ZipLetter Symbol → Unit ⊕ Q → Prop
  | loop (v : Symbol) : PrefixLetter B (.inl ()) (matchingLetter v) (.inl ())
  | copy {p q : Q} {a : ZipLetter Symbol} :
      (p,a,q) ∈ B.labeled → PrefixLetter B (.inr p) a (.inr q)

private theorem mem_prefix_epsilon (B : TraceNFA (ZipLetter Symbol) Q)
    (e : (Unit ⊕ Q) × (Unit ⊕ Q)) :
    e ∈ (prependMatchingStar B).epsilon ↔ PrefixSilent B e.1 e.2 := by
  simp only [prependMatchingStar, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨q,h,rfl⟩ | ⟨⟨p,q⟩,h,rfl⟩)
    · exact .enter h
    · exact .copy h
  · rcases e with ⟨p,q⟩
    intro h
    cases h with
    | @enter q h => exact Or.inl ⟨q,h,rfl⟩
    | @copy p q h => exact Or.inr ⟨(p,q),h,rfl⟩

private theorem mem_prefix_labeled (B : TraceNFA (ZipLetter Symbol) Q)
    (e : (Unit ⊕ Q) × ZipLetter Symbol × (Unit ⊕ Q)) :
    e ∈ (prependMatchingStar B).labeled ↔ PrefixLetter B e.1 e.2.1 e.2.2 := by
  simp only [prependMatchingStar, Finset.mem_union, Finset.mem_image, mem_matchingLoops]
  constructor
  · rintro (⟨v,rfl⟩ | ⟨⟨p,a,q⟩,h,rfl⟩)
    · exact .loop v
    · exact .copy h
  · rcases e with ⟨p,a,q⟩
    intro h
    cases h with
    | loop v => exact Or.inl ⟨v,rfl⟩
    | @copy p q a h => exact Or.inr ⟨(p,a,q),h,rfl⟩

private theorem copy_path (B : TraceNFA (ZipLetter Symbol) Q) {p q : Q} {w : ZipWord Symbol}
    (path : B.toTraceGraph.Path p w q) :
    (prependMatchingStar B).toTraceGraph.Path (.inr p) w (.inr q) :=
  path.map Sum.inr
    (fun h => (mem_prefix_epsilon B _).mpr (.copy h))
    (fun h => (mem_prefix_labeled B _).mpr (.copy h))

private theorem matching_path (B : TraceNFA (ZipLetter Symbol) Q) {w : ZipWord Symbol}
    (mem : w ∈ matchingStar) : (prependMatchingStar B).toTraceGraph.Path (.inl ()) w (.inl ()) := by
  obtain ⟨vs,rfl⟩ := mem_matchingStar_iff.mp mem
  clear mem
  induction vs with
  | nil => exact .nil _
  | cons v vs ih => exact .letter ((mem_prefix_labeled B _).mpr (.loop v)) ih

/-- A path ending in the source either stayed there or crossed from the
prefix after reading a matching word. -/
private inductive PrefixRun (B : TraceNFA (ZipLetter Symbol) Q) (q : Q) :
    Unit ⊕ Q → ZipWord Symbol → Prop
  | body {p w} : B.toTraceGraph.Path p w q → PrefixRun B q (.inr p) w
  | crossed {u v i} : u ∈ matchingStar → i ∈ B.start → B.toTraceGraph.Path i v q →
      PrefixRun B q (.inl ()) (u ++ v)

private theorem analyze_path (B : TraceNFA (ZipLetter Symbol) Q) {s : Unit ⊕ Q} {q : Q}
    {w : ZipWord Symbol} (run : (prependMatchingStar B).toTraceGraph.Path s w (.inr q)) :
    PrefixRun B q s w := by
  generalize eq : (Sum.inr q : Unit ⊕ Q) = endpoint at run
  induction run with
  | nil p =>
    subst p
    exact .body (.nil _)
  | @silent p r t w edge _ ih =>
    have rest := ih eq
    cases (mem_prefix_epsilon B (p,r)).mp edge with
    | enter initial =>
      cases rest with
      | body path => exact PrefixRun.crossed (u := []) nil_mem_matchingStar initial path
    | copy old =>
      cases rest with
      | body path => exact .body (.silent old path)
  | @letter p r t a w edge _ ih =>
    have rest := ih eq
    cases (mem_prefix_labeled B (p,a,r)).mp edge with
    | loop v =>
      cases rest with
      | @crossed u w i mem initial path =>
        have head : [matchingLetter v] ∈ matchingStar := mem_matchingStar_iff.mpr ⟨[v],rfl⟩
        exact PrefixRun.crossed (u := matchingLetter v :: u) (matchingStar_append head mem) initial path
    | copy old =>
      cases rest with
      | body path => exact .body (.letter old path)

theorem prependMatchingStar_correct (B : TraceNFA (ZipLetter Symbol) Q) :
    (prependMatchingStar B).language = matchingStar * B.language := by
  apply Language.ext
  intro w
  rw [TraceNFA.mem_language, Language.mem_mul]
  constructor
  · rintro ⟨p,hp,q,hq,run⟩
    obtain rfl := Finset.mem_singleton.mp (show p ∈ ({.inl ()} : Finset (Unit ⊕ Q)) from hp)
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hq
    cases analyze_path B run with
    | @crossed u v i mu hi path => exact ⟨u,mu,v,B.mem_language.mpr ⟨i,hi,f,hf,path⟩,rfl⟩
  · rintro ⟨u,mu,v,mv,rfl⟩
    obtain ⟨i,hi,f,hf,path⟩ := B.mem_language.mp mv
    refine ⟨.inl (),Finset.mem_singleton_self _, .inr f,Finset.mem_image_of_mem Sum.inr hf,?_⟩
    exact (matching_path B mu).append (.silent ((mem_prefix_epsilon B _).mpr (.enter hi)) (copy_path B path))

def poppushCanonicalAutomaton (A : TraceNFA (TraceOp Symbol) Q) :
    TraceNFA (ZipLetter Symbol) (Unit ⊕ ZipState (Q × Phase)) :=
  prependMatchingStar (zippedCanonicalAutomaton A)

theorem poppushCanonicalAutomaton_prefix (A : TraceNFA (TraceOp Symbol) Q) :
    (poppushCanonicalAutomaton A).language =
      matchingStar * zipLanguage (filterLanguage (pushpop A.language)) := by
  rw [poppushCanonicalAutomaton, prependMatchingStar_correct, zippedCanonicalAutomaton_correct]

theorem poppushCanonicalAutomaton_correct (A : TraceNFA (TraceOp Symbol) Q) :
    (poppushCanonicalAutomaton A).language =
      zipLanguage (poppush (filterLanguage (pushpop A.language))) := by
  rw [poppushCanonicalAutomaton_prefix, lemma_3_4]

end Prefix

/-- StacKAT Lemma 3.6: compile, saturate, filter, zip, and prepend the matching star. -/
theorem lemma_3_6 (p : Program Symbol) :
    (poppushCanonicalAutomaton (compileNFA p)).language =
      zipLanguage (poppush (filterLanguage (pushpop (traceLanguage p)))) := by
  rw [poppushCanonicalAutomaton_correct, compileNFA_correct]

end StacKATLean.PushPop
