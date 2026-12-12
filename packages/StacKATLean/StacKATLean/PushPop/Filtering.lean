import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import StacKATLean.PushPop.PushPopClosure

namespace StacKATLean.PushPop

open DyNetKAT.NetKAT KATLean Relation

variable {Symbol : Type}

inductive Phase
  | beforePush
  | afterPush
  deriving DecidableEq, Fintype

/-- The transition table of the pop-then-push recognizer. -/
def Phase.advance : Phase → TraceOp Symbol → Option Phase
  | .beforePush, .pop _ => some .beforePush
  | _, .push _ => some .afterPush
  | .afterPush, .pop _ => none

/-- The optional phase includes a rejecting sink. -/
def scanPhase (phase : Option Phase) (w : Word Symbol) : Option Phase :=
  w.foldl (fun st op => st.bind (·.advance op)) phase

theorem scanPhase_append (phase : Option Phase) (u v : Word Symbol) :
    scanPhase phase (u ++ v) = scanPhase (scanPhase phase u) v :=
  List.foldl_append

@[simp] theorem scanPhase_none (w : Word Symbol) : scanPhase none w = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

def PopPushWords : Language (TraceOp Symbol) :=
  {w | ∃ phase, scanPhase (some .beforePush) w = some phase}

def filterLanguage (L : Language (TraceOp Symbol)) : Language (TraceOp Symbol) :=
  (L ⊓ PopPushWords)

@[simp] theorem mem_filterLanguage {L : Language (TraceOp Symbol)} {w : Word Symbol} :
    w ∈ filterLanguage L ↔ w ∈ L ∧ w ∈ PopPushWords := Iff.rfl

theorem filterLanguage_subset (L : Language (TraceOp Symbol)) : filterLanguage L ≤ L :=
  inf_le_left

theorem filterLanguage_mono : Monotone (@filterLanguage Symbol) :=
  fun _ _ h => inf_le_inf_right _ h

@[simp] theorem filterLanguage_idem (L : Language (TraceOp Symbol)) :
    filterLanguage (filterLanguage L) = filterLanguage L := by
  simp [filterLanguage, inf_assoc]

@[simp] theorem empty_mem_popPushWords : ([] : Word Symbol) ∈ PopPushWords :=
  ⟨.beforePush, rfl⟩

@[simp] theorem scanPhase_pops (vs : List Symbol) :
    scanPhase (some .beforePush) (vs.map TraceOp.pop) = some .beforePush := by
  induction vs with
  | nil => rfl
  | cons _ _ ih => exact ih

@[simp] theorem scanPhase_pushes_after (vs : List Symbol) :
    scanPhase (some .afterPush) (vs.map TraceOp.push) = some .afterPush := by
  induction vs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem scanPhase_after_iff {w : Word Symbol} {phase : Phase} :
    scanPhase (some .afterPush) w = some phase ↔
      (∃ vs : List Symbol, w = vs.map TraceOp.push) ∧ phase = .afterPush := by
  constructor
  · intro run
    induction w with
    | nil =>
      exact ⟨⟨[], rfl⟩, (Option.some.inj run).symm⟩
    | cons op w ih =>
      cases op with
      | pop v =>
        change scanPhase none w = some phase at run
        simp at run
      | push v =>
        obtain ⟨⟨vs,rfl⟩, last⟩ := ih run
        exact ⟨⟨v :: vs,rfl⟩, last⟩
  · rintro ⟨⟨vs,rfl⟩, rfl⟩
    exact scanPhase_pushes_after vs

theorem mem_popPushWords_iff {w : Word Symbol} :
    w ∈ PopPushWords ↔ ∃ pops pushes : List Symbol, w = pops.map TraceOp.pop ++ pushes.map TraceOp.push := by
  constructor
  · rintro ⟨phase, run⟩
    induction w with
    | nil => exact ⟨[], [], rfl⟩
    | cons op w ih =>
      cases op with
      | pop v =>
        obtain ⟨ps, qs, eq⟩ := ih run
        exact ⟨v :: ps, qs, congrArg (TraceOp.pop v :: ·) eq⟩
      | push v =>
        obtain ⟨⟨qs,rfl⟩, _⟩ := scanPhase_after_iff.mp run
        exact ⟨[], v :: qs, rfl⟩
  · rintro ⟨ps, qs, rfl⟩
    change ∃ phase, scanPhase (some .beforePush) _ = some phase
    rw [scanPhase_append, scanPhase_pops]
    cases qs with
    | nil => exact ⟨.beforePush, rfl⟩
    | cons v qs => exact ⟨.afterPush, scanPhase_pushes_after qs⟩

/-- The language of singleton letters selected by a constructor. -/
def letterLanguage (f : Symbol → TraceOp Symbol) : Language (TraceOp Symbol) :=
  {w | ∃ v, w = [f v]}

theorem mem_letterLanguage_star_iff (f : Symbol → TraceOp Symbol) (w : Word Symbol) :
    w ∈ KStar.kstar (letterLanguage f) ↔ ∃ vs : List Symbol, w = vs.map f := by
  constructor
  · intro mem
    obtain ⟨words, rfl, letters⟩ := Language.mem_kstar.mp mem
    clear mem
    induction words with
    | nil => exact ⟨[], rfl⟩
    | cons word rest ih =>
      obtain ⟨v,rfl⟩ := letters word List.mem_cons_self
      obtain ⟨vs, eq⟩ := ih (fun u hu => letters u (List.mem_cons_of_mem _ hu))
      exact ⟨v :: vs, congrArg (f v :: ·) eq⟩
  · rintro ⟨vs,rfl⟩
    induction vs with
    | nil => exact Language.nil_mem_kstar _
    | cons v vs ih =>
      obtain ⟨words, eq, letters⟩ := Language.mem_kstar.mp ih
      exact ⟨[f v] :: words, congrArg (f v :: ·) eq,
        List.forall_mem_cons.mpr ⟨⟨v,rfl⟩, letters⟩⟩

theorem popPushWords_eq_star :
    (PopPushWords : Language (TraceOp Symbol)) =
      KStar.kstar (letterLanguage TraceOp.pop) * KStar.kstar (letterLanguage TraceOp.push) := by
  apply Language.ext
  intro w
  rw [mem_popPushWords_iff, Language.mem_mul]
  simp only [mem_letterLanguage_star_iff]
  constructor
  · rintro ⟨ps,qs,rfl⟩
    exact ⟨_,⟨ps,rfl⟩,_,⟨qs,rfl⟩,rfl⟩
  · rintro ⟨_,⟨ps,rfl⟩,_,⟨qs,rfl⟩,eq⟩
    exact ⟨ps,qs,eq.symm⟩

theorem pops_mem_popPushWords (vs : List Symbol) : vs.map TraceOp.pop ∈ PopPushWords :=
  ⟨.beforePush, scanPhase_pops vs⟩

theorem pushes_mem_popPushWords (vs : List Symbol) : vs.map TraceOp.push ∈ PopPushWords :=
  mem_popPushWords_iff.mpr ⟨[], vs, rfl⟩

theorem phaseCompatible_append {u v : Word Symbol} {mid last : Phase}
    (first : scanPhase (some .beforePush) u = some mid)
    (second : scanPhase (some mid) v = some last) : u ++ v ∈ PopPushWords :=
  ⟨last, by rw [scanPhase_append, first, second]⟩

theorem push_pop_not_mem_popPushWords (a b : Symbol) :
    [TraceOp.push a, .pop b] ∉ PopPushWords := by
  rintro ⟨_, h⟩
  cases h

/-- A push and a pop are individually accepted, but their concatenation
crosses the phase boundary in the forbidden direction. -/
theorem popPushWords_not_closed_under_append (a : Symbol) :
    ¬ ∀ u v : Word Symbol, u ∈ PopPushWords → v ∈ PopPushWords → u ++ v ∈ PopPushWords :=
  fun close => push_pop_not_mem_popPushWords a a
    (close [.push a] [.pop a] (pushes_mem_popPushWords [a]) (pops_mem_popPushWords [a]))

/-- This witness uses only phases and a rejecting sink, even for an infinite alphabet. -/
theorem popPushWords_regular : (PopPushWords : Language (TraceOp Symbol)).IsRegular := by
  let M : DFA (TraceOp Symbol) (Option Phase) :=
    ⟨fun st op => st.bind (·.advance op), some .beforePush, {st | ∃ p, st = some p}⟩
  exact ⟨Option Phase, inferInstance, M, rfl⟩

section Automaton

variable {Q : Type} [Fintype Q] [DecidableEq Q] [DecidableEq Symbol]

/-- Product with the two live phases. Only existing edges are visited. -/
def filterAutomaton (A : TraceNFA (TraceOp Symbol) Q) : TraceNFA (TraceOp Symbol) (Q × Phase) where
  start := A.start.image fun q => (q, .beforePush)
  accept := A.accept.product Finset.univ
  epsilon := A.epsilon.biUnion fun e =>
    Finset.univ.image fun phase => ((e.1, phase), (e.2, phase))
  labeled := A.labeled.biUnion fun e =>
    match e.2.1 with
    | .push v => {((e.1, .beforePush), .push v, (e.2.2, .afterPush)),
                  ((e.1, .afterPush), .push v, (e.2.2, .afterPush))}
    | .pop v => {((e.1, .beforePush), .pop v, (e.2.2, .beforePush))}

@[simp] theorem mem_filter_start (A : TraceNFA (TraceOp Symbol) Q) (q : Q) (ph : Phase) :
    (q,ph) ∈ (filterAutomaton A).start ↔ q ∈ A.start ∧ ph = .beforePush := by
  simp [filterAutomaton, eq_comm]

@[simp] theorem mem_filter_accept (A : TraceNFA (TraceOp Symbol) Q) (q : Q) (ph : Phase) :
    (q,ph) ∈ (filterAutomaton A).accept ↔ q ∈ A.accept := by
  simp [filterAutomaton]

theorem mem_filter_epsilon (A : TraceNFA (TraceOp Symbol) Q) (p q : Q) (s t : Phase) :
    ((p,s),(q,t)) ∈ (filterAutomaton A).epsilon ↔ (p,q) ∈ A.epsilon ∧ s = t := by
  simp [filterAutomaton, Finset.mem_biUnion, Finset.mem_image, and_assoc, eq_comm]

theorem mem_filter_labeled (A : TraceNFA (TraceOp Symbol) Q) (p q : Q) (s t : Phase)
    (op : TraceOp Symbol) :
    ((p,s),op,(q,t)) ∈ (filterAutomaton A).labeled ↔
      (p,op,q) ∈ A.labeled ∧ s.advance op = some t := by
  simp only [filterAutomaton, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨i,a,j⟩, edge, mem⟩
    cases a with
    | push v =>
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at mem
      rcases mem with ⟨⟨rfl,rfl⟩,rfl,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl,rfl⟩ <;> exact ⟨edge,rfl⟩
    | pop v =>
      simp only [Finset.mem_singleton, Prod.mk.injEq] at mem
      obtain ⟨⟨rfl,rfl⟩,rfl,rfl,rfl⟩ := mem
      exact ⟨edge,rfl⟩
  · rintro ⟨edge, h⟩
    refine ⟨(p,op,q),edge,?_⟩
    cases op <;> cases s <;> cases t <;> simp_all [Phase.advance]

private theorem filter_path_forward (A : TraceNFA (TraceOp Symbol) Q) {p q : Q × Phase}
    {w : Word Symbol} (path : (filterAutomaton A).toTraceGraph.Path p w q) :
    A.toTraceGraph.Path p.1 w q.1 ∧ scanPhase (some p.2) w = some q.2 := by
  induction path with
  | nil => exact ⟨.nil _,rfl⟩
  | @silent p q r w edge _ ih =>
    obtain ⟨old, same⟩ := (mem_filter_epsilon A p.1 q.1 p.2 q.2).mp edge
    exact ⟨.silent old ih.1, same.symm ▸ ih.2⟩
  | @letter p q r a w edge _ ih =>
    obtain ⟨old, phase⟩ := (mem_filter_labeled A p.1 q.1 p.2 q.2 a).mp edge
    refine ⟨.letter old ih.1, ?_⟩
    change scanPhase (p.2.advance a) w = _
    rw [phase, ih.2]

private theorem filter_path_backward (A : TraceNFA (TraceOp Symbol) Q) {p q : Q}
    {w : Word Symbol} (path : A.toTraceGraph.Path p w q) {s t : Phase}
    (run : scanPhase (some s) w = some t) : (filterAutomaton A).toTraceGraph.Path (p,s) w (q,t) := by
  induction path generalizing s with
  | nil p =>
    obtain rfl := Option.some.inj run
    exact .nil _
  | silent edge _ ih =>
    exact .silent ((mem_filter_epsilon A _ _ _ _).mpr ⟨edge,rfl⟩) (ih run)
  | @letter p q r a w edge _ ih =>
    change scanPhase (s.advance a) w = _ at run
    cases eq : s.advance a with
    | none => rw [eq, scanPhase_none] at run; contradiction
    | some mid =>
      rw [eq] at run
      exact .letter ((mem_filter_labeled A p q s mid a).mpr ⟨edge,eq⟩) (ih run)

theorem filterAutomaton_correct (A : TraceNFA (TraceOp Symbol) Q) :
    (filterAutomaton A).language = filterLanguage A.language := by
  apply Language.ext
  intro w
  rw [mem_filterLanguage, TraceNFA.mem_language, TraceNFA.mem_language]
  constructor
  · rintro ⟨⟨p,s⟩, hp, ⟨q,t⟩, hq, path⟩
    obtain ⟨start, rfl⟩ := (mem_filter_start A p s).mp hp
    obtain ⟨old, run⟩ := filter_path_forward A path
    exact ⟨⟨p,start,q,(mem_filter_accept A q t).mp hq,old⟩, ⟨t,run⟩⟩
  · rintro ⟨⟨p,hp,q,hq,path⟩,⟨t,run⟩⟩
    exact ⟨(p,.beforePush), (mem_filter_start A p _).mpr ⟨hp,rfl⟩,
      (q,t), (mem_filter_accept A q t).mpr hq, filter_path_backward A path run⟩

theorem filterAutomaton_accepts_iff (A : TraceNFA (TraceOp Symbol) Q) (w : Word Symbol) :
    w ∈ (filterAutomaton A).language ↔ w ∈ A.language ∧ w ∈ PopPushWords := by
  rw [filterAutomaton_correct, mem_filterLanguage]

end Automaton

/-- A word outside the two phases contains adjacent push and pop letters. -/
theorem popPush_or_adjacent (w : Word Symbol) : w ∈ PopPushWords ∨
    ∃ x y a b, w = x ++ .push a :: .pop b :: y := by
  induction w with
  | nil => exact Or.inl empty_mem_popPushWords
  | cons op w ih =>
    rcases ih with ok | ⟨x,y,a,b,eq⟩
    · obtain ⟨ps,qs,rfl⟩ := mem_popPushWords_iff.mp ok
      cases op with
      | pop v => exact Or.inl (mem_popPushWords_iff.mpr ⟨v :: ps, qs, rfl⟩)
      | push v =>
        cases ps with
        | nil => exact Or.inl (pushes_mem_popPushWords (v :: qs))
        | cons p ps => exact Or.inr ⟨[], _, v, p, rfl⟩
    · exact Or.inr ⟨op :: x,y,a,b,congrArg (op :: ·) eq⟩

variable {schema : PacketSchema}

theorem wordSem_mismatch_context (x y : Word Symbol) {a b : Symbol} (different : a ≠ b) :
    wordSem (schema := schema) (x ++ .push a :: .pop b :: y) = 0 := by
  have pair : wordSem (schema := schema) [.push a,.pop b] = 0 := by
    change opSem (.push a) * (opSem (.pop b) * 1) = _
    rw [mul_one]
    exact push_pop_mismatch different
  change wordSem (x ++ ([TraceOp.push a, .pop b] ++ y)) = _
  rw [wordSem_append, wordSem_append [.push a, .pop b], pair, zero_mul, mul_zero]

/-- Every successful trace reduces to a pop-then-push trace. Strict length
decrease justifies the induction, with no bound on the starting trace. -/
theorem successful_reduces_popPush (w : Word Symbol) {s t : State schema Symbol}
    (run : (wordSem w).holds s t) : ∃ v ∈ PopPushWords, Reduces w v := by
  rcases popPush_or_adjacent w with ok | ⟨x,y,a,b,rfl⟩
  · exact ⟨w,ok,.refl⟩
  · by_cases eq : a = b
    · subst b
      have shorter : (wordSem (x ++ y)).holds s t := by
        rwa [wordSem_cancel_context] at run
      obtain ⟨v,ok,red⟩ := successful_reduces_popPush (x ++ y) shorter
      exact ⟨v,ok,red.head (Cancels.pair x y a)⟩
    · rw [wordSem_mismatch_context x y eq] at run
      exact False.elim run
termination_by w.length
decreasing_by simp_all; omega

theorem languageSem_filter_of_pushpop_closed (L : Language (TraceOp Symbol)) (hclosed : pushpop L = L) :
    languageSem (schema := schema) (filterLanguage L) = languageSem L := by
  apply Rel.ext_holds
  intro s t
  constructor
  · rintro ⟨w,⟨mem,_⟩,run⟩
    exact ⟨w,mem,run⟩
  · rintro ⟨w,mem,run⟩
    obtain ⟨v,valid,red⟩ := successful_reduces_popPush w run
    have inClosure : v ∈ pushpop L := ⟨w,mem,red⟩
    rw [hclosed] at inClosure
    have same := wordSem_of_reduces (schema := schema) red
    exact ⟨v, ⟨inClosure,valid⟩, same ▸ run⟩

theorem languageSem_filter_pushpop (L : Language (TraceOp Symbol)) :
    languageSem (schema := schema) (filterLanguage (pushpop L)) = languageSem L := by
  rw [languageSem_filter_of_pushpop_closed _ (pushpop_idem L), languageSem_pushpop]

def canonicalFilter (L : Language (TraceOp Symbol)) : Language (TraceOp Symbol) :=
  filterLanguage (pushpop L)

section Pipeline

variable {Q : Type} [Fintype Q] [DecidableEq Q] [DecidableEq Symbol]

def canonicalFilterAutomaton (A : TraceNFA (TraceOp Symbol) Q) : TraceNFA (TraceOp Symbol) (Q × Phase) :=
  filterAutomaton (pushpopAutomaton A)

theorem canonicalFilterAutomaton_correct (A : TraceNFA (TraceOp Symbol) Q) :
    (canonicalFilterAutomaton A).language = canonicalFilter A.language := by
  rw [canonicalFilterAutomaton, filterAutomaton_correct, lemma_3_1, canonicalFilter]

theorem compileNFA_canonicalFilter_correct (p : Program Symbol) :
    (canonicalFilterAutomaton (compileNFA p)).language = filterLanguage (pushpop (traceLanguage p)) := by
  rw [canonicalFilterAutomaton_correct, compileNFA_correct, canonicalFilter]

theorem denote_compileNFA_canonicalFilter (p : Program Symbol) :
    denote (embedPushPop (schema := schema) p) =
      languageSem (canonicalFilterAutomaton (compileNFA p)).language := by
  rw [compileNFA_canonicalFilter_correct, languageSem_filter_pushpop, lemma_3_8]

end Pipeline

end StacKATLean.PushPop
