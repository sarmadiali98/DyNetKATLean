import StacKATLean.PushPop.Semantics

namespace StacKATLean.PushPop

open DyNetKAT.NetKAT KATLean

variable {schema : PacketSchema} {Symbol : Type}

/-- Jacobs et al., StacKAT, Lemma 3.8. The relation ranges over every
header and every initial and final stack. -/
theorem lemma_3_8 (p : Program Symbol) :
    denote (embedPushPop (schema := schema) p) = languageSem (traceLanguage p) := by
  induction p with
  | zero => exact languageSem_zero.symm
  | one => exact languageSem_one.symm
  | push v => rw [traceLanguage_push, languageSem_singleton, wordSem_singleton]; rfl
  | pop v => rw [traceLanguage_pop, languageSem_singleton, wordSem_singleton]; rfl
  | union p q hp hq =>
    change denote (embedPushPop p) + denote (embedPushPop q) = _
    rw [hp, hq, traceLanguage_union, languageSem_add]
  | seq p q hp hq =>
    change denote (embedPushPop p) * denote (embedPushPop q) = _
    rw [hp, hq, traceLanguage_seq, languageSem_mul]
  | star p ih =>
    change KStar.kstar (denote (embedPushPop p)) = _
    rw [ih, traceLanguage_star, languageSem_star]

theorem execution_iff_trace (p : Program Symbol) (x y : State schema Symbol) :
    (denote (embedPushPop p)).holds x y ↔
      ∃ w ∈ traceLanguage p, (wordSem w).holds x y := by
  rw [lemma_3_8]
  rfl

theorem preserves_header (p : Program Symbol) {x y : State schema Symbol}
    (step : (denote (embedPushPop p)).holds x y) : x.1 = y.1 := by
  obtain ⟨w, _, run⟩ := (execution_iff_trace p x y).mp step
  exact wordSem_preserves_header w run

theorem push_pop (v : Symbol) :
    denote (embedPushPop (schema := schema) (.seq (.push v) (.pop v))) = 1 := by
  apply Rel.ext_holds
  intro x y
  change (∃ z, z = (x.1, v :: x.2) ∧ z = (y.1, v :: y.2)) ↔ x = y
  constructor
  · rintro ⟨_, rfl, eq⟩
    have head := congrArg Prod.fst eq
    exact Prod.ext head (List.cons.inj (congrArg Prod.snd eq)).2
  · rintro rfl
    exact ⟨_, rfl, rfl⟩

theorem push_pop_mismatch {v w : Symbol} (different : v ≠ w) :
    denote (embedPushPop (schema := schema) (.seq (.push v) (.pop w))) = 0 := by
  apply Rel.ext_holds
  intro x y
  change (∃ z, z = (x.1, v :: x.2) ∧ z = (y.1, w :: y.2)) ↔ False
  constructor
  · rintro ⟨_, rfl, eq⟩
    exact different (List.cons.inj (congrArg Prod.snd eq)).1
  · exact False.elim

theorem pop_push_holds (v : Symbol) (x y : State schema Symbol) :
    (denote (embedPushPop (.seq (.pop v) (.push v)))).holds x y ↔
      x = y ∧ ∃ t, x.2 = v :: t := by
  change (∃ z : State schema Symbol, x = (z.1, v :: z.2) ∧ y = (z.1, v :: z.2)) ↔ _
  constructor
  · rintro ⟨z, first, last⟩
    exact ⟨first.trans last.symm, z.2, congrArg Prod.snd first⟩
  · rintro ⟨rfl, t, stack⟩
    exact ⟨(x.1, t), Prod.ext rfl stack, Prod.ext rfl stack⟩

theorem pop_push_le_one (v : Symbol) :
    denote (embedPushPop (schema := schema) (.seq (.pop v) (.push v))) ≤ 1 :=
  Rel.le_iff.mpr fun x y step => ((pop_push_holds v x y).mp step).1

/-- Raw trace equality implies semantic equality. The converse fails even
for a single matching push/pop pair (see the regression file). -/
theorem equivalent_of_traceLanguage_eq {p q : Program Symbol}
    (eq : traceLanguage p = traceLanguage q) :
    Equivalent (embedPushPop (schema := schema) p) (embedPushPop q) := by
  change denote (embedPushPop p) = denote (embedPushPop q)
  rw [lemma_3_8, lemma_3_8, eq]

end StacKATLean.PushPop
