import StacKATLean.PushPop.Automata
import StacKATLean.PushPop.Saturation
import StacKATLean.PushPop.Correspondence

namespace StacKATLean.PushPop

open DyNetKAT.NetKAT KATLean Relation

variable {Symbol : Type}

/-- Delete exactly one adjacent, matching push/pop pair in a word. -/
inductive Cancels : Word Symbol → Word Symbol → Prop
  | pair (x y : Word Symbol) (v : Symbol) :
      Cancels (x ++ .push v :: .pop v :: y) (x ++ y)

abbrev Reduces {Symbol : Type} := ReflTransGen (@Cancels Symbol)

/-- Figure 2, including the original word and every finite reduction. -/
def pushpop (L : Language (TraceOp Symbol)) : Language (TraceOp Symbol) :=
  {w | ∃ u ∈ L, Reduces u w}

theorem subset_pushpop (L : Language (TraceOp Symbol)) : L ≤ pushpop L :=
  fun _ h => ⟨_, h, .refl⟩

theorem mem_pushpop_of_reduces {L : Language (TraceOp Symbol)} {u w : Word Symbol}
    (mem : u ∈ pushpop L) (red : Reduces u w) : w ∈ pushpop L := by
  obtain ⟨v, h, first⟩ := mem
  exact ⟨v, h, first.trans red⟩

theorem mem_pushpop_of_cancels {L : Language (TraceOp Symbol)} {u w : Word Symbol}
    (mem : u ∈ pushpop L) (red : Cancels u w) : w ∈ pushpop L :=
  mem_pushpop_of_reduces mem (.single red)

theorem pushpop_idem (L : Language (TraceOp Symbol)) : pushpop (pushpop L) = pushpop L := by
  apply le_antisymm _ (subset_pushpop _)
  rintro w ⟨u, h, red⟩
  exact mem_pushpop_of_reduces h red

theorem pushpop_mono : Monotone (@pushpop Symbol) := by
  rintro L M sub w ⟨u, h, red⟩
  exact ⟨u, sub h, red⟩

theorem Reduces.context {u w : Word Symbol} (red : Reduces u w) (x y : Word Symbol) :
    Reduces (x ++ u ++ y) (x ++ w ++ y) := by
  induction red with
  | refl => exact .refl
  | tail _ step ih =>
    apply ReflTransGen.tail ih
    cases step with
    | pair p q v =>
      simpa only [List.append_assoc, List.cons_append] using Cancels.pair (x ++ p) (q ++ y) v

theorem Reduces.append {u v w z : Word Symbol} (left : Reduces u v) (right : Reduces w z) :
    Reduces (u ++ w) (v ++ z) := by
  have first : Reduces (u ++ w) (v ++ w) := by simpa using left.context [] w
  have last : Reduces (v ++ w) (v ++ z) := by simpa using right.context v []
  exact first.trans last

variable {Q : Type} [DecidableEq Symbol] [Fintype Q] [DecidableEq Q]

private theorem cancel_path (A : TraceNFA (TraceOp Symbol) Q) {p q : Q} {u w : Word Symbol}
    (path : (pushpopAutomaton A).toTraceGraph.Path p u q) (red : Cancels u w) :
    (pushpopAutomaton A).toTraceGraph.Path p w q := by
  cases red with
  | pair x y v =>
    obtain ⟨i, first, more⟩ := path.split
    obtain ⟨j, pPush, more⟩ := more.split (u := [TraceOp.push v])
    obtain ⟨k, pPop, last⟩ := more.split (u := [TraceOp.pop v])
    obtain ⟨p₁,p₂,before,push,after⟩ := pPush.singleton
    obtain ⟨p₃,p₄,beforePop,pop,afterPop⟩ := pPop.singleton
    have mid := empty_path_edge A (after.append beforePop)
    have shortcut := TraceGraph.skip (epsilon_shortcut A push mid pop)
    have skipBoth := before.append (shortcut.append afterPop)
    exact first.append (skipBoth.append last)

private def Expands (G : TraceGraph (TraceOp Symbol) Q) (E : Finset (Q × Q)) : Prop :=
  ∀ ⦃p q⦄, (p,q) ∈ E → ∃ w, G.Path p w q ∧ Reduces w []

private theorem expands_round (G : TraceGraph (TraceOp Symbol) Q)
    (E : Finset (Q × Q)) (ok : Expands G E) : Expands G (epsilonRound G E) := by
  intro p s edge
  rcases (mem_epsilonRound G E p s).mp edge with old | rfl | ⟨q,left,right⟩ |
    ⟨v,q,r,push,mid,pop⟩
  · exact ok old
  · exact ⟨[], .nil _, .refl⟩
  · obtain ⟨x, pLeft, rLeft⟩ := ok left
    obtain ⟨y, pRight, rRight⟩ := ok right
    exact ⟨x ++ y, pLeft.append pRight, rLeft.append rRight⟩
  · obtain ⟨x, pMid, rMid⟩ := ok mid
    refine ⟨.push v :: (x ++ [.pop v]), .letter push (pMid.append (TraceGraph.once pop)), ?_⟩
    have inside := rMid.context [.push v] [.pop v]
    exact inside.tail (Cancels.pair [] [] v)

private theorem expand_path (A : TraceNFA (TraceOp Symbol) Q) {p q : Q} {w : Word Symbol}
    (path : (pushpopAutomaton A).toTraceGraph.Path p w q) :
    ∃ u, A.toTraceGraph.Path p u q ∧ Reduces u w := by
  have base : Expands A.toTraceGraph A.epsilon := fun {_ _} edge => ⟨[], TraceGraph.skip edge, .refl⟩
  have ok := (saturateEpsilon_invariant A.toTraceGraph _ (expands_round A.toTraceGraph) _ base).2
  induction path with
  | nil => exact ⟨[], .nil _, .refl⟩
  | silent edge _ ih =>
    obtain ⟨u, first, redFirst⟩ := ok edge
    obtain ⟨v, last, redLast⟩ := ih
    exact ⟨u ++ v, first.append last, redFirst.append redLast⟩
  | @letter p q r a w edge _ ih =>
    obtain ⟨u, last, red⟩ := ih
    exact ⟨a :: u, .letter edge last, Reduces.append (.refl : Reduces [a] [a]) red⟩

/-- StacKAT Lemma 3.1. Soundness expands each shortcut into an original
path whose word reduces to epsilon. Completeness contracts a matching
pair even when the path traverses previously inserted epsilon edges. -/
theorem lemma_3_1 (A : TraceNFA (TraceOp Symbol) Q) :
    (pushpopAutomaton A).language = pushpop A.language := by
  apply Language.ext
  intro w
  constructor
  · intro mem
    obtain ⟨p,hp,q,hq,path⟩ := (TraceNFA.mem_language _).mp mem
    obtain ⟨u, original, red⟩ := expand_path A path
    exact ⟨u, (A.mem_language).mpr ⟨p,hp,q,hq,original⟩, red⟩
  · rintro ⟨u, mem, red⟩
    obtain ⟨p,hp,q,hq,path⟩ := A.mem_language.mp mem
    have lifted : (pushpopAutomaton A).toTraceGraph.Path p u q :=
      path.map id (fun edge => subset_saturateEpsilon _ _ edge) (fun edge => edge)
    refine (TraceNFA.mem_language _).mpr ⟨p,hp,q,hq,?_⟩
    induction red with
    | refl => exact lifted
    | tail _ step ih => exact cancel_path A ih step

theorem compileNFA_pushpop_correct (p : Program Symbol) :
    (pushpopAutomaton (compileNFA p)).language = pushpop (traceLanguage p) := by
  rw [lemma_3_1, compileNFA_correct]

variable {schema : PacketSchema}

omit [DecidableEq Symbol] in
theorem wordSem_cancel_context (x y : Word Symbol) (v : Symbol) :
    wordSem (schema := schema) (x ++ .push v :: .pop v :: y) = wordSem (x ++ y) := by
  have pair : wordSem (schema := schema) [.push v, .pop v] = 1 := by
    change opSem (.push v) * (opSem (.pop v) * 1) = _
    rw [mul_one]
    exact push_pop v
  change wordSem (x ++ ([TraceOp.push v, .pop v] ++ y)) = _
  rw [wordSem_append, wordSem_append [.push v, .pop v], pair, one_mul, wordSem_append]

omit [DecidableEq Symbol] in
theorem wordSem_of_reduces {u w : Word Symbol} (red : Reduces u w) :
    wordSem (schema := schema) u = wordSem w := by
  induction red with
  | refl => rfl
  | tail _ step ih =>
    rw [ih]
    cases step with
    | pair x y v => exact wordSem_cancel_context x y v

omit [DecidableEq Symbol] in
theorem languageSem_pushpop (L : Language (TraceOp Symbol)) :
    languageSem (schema := schema) (pushpop L) = languageSem L := by
  apply Rel.ext_holds
  intro x y
  constructor
  · rintro ⟨w, ⟨u, mem, red⟩, step⟩
    exact ⟨u, mem, wordSem_of_reduces red ▸ step⟩
  · rintro ⟨w, mem, step⟩
    exact ⟨w, subset_pushpop L mem, step⟩

theorem denote_compileNFA_pushpop (p : Program Symbol) :
    denote (embedPushPop (schema := schema) p) =
      languageSem (pushpopAutomaton (compileNFA p)).language := by
  rw [lemma_3_8, compileNFA_pushpop_correct, languageSem_pushpop]

end StacKATLean.PushPop
