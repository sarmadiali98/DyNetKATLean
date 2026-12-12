import StacKATLean.PushPop.Language

namespace StacKATLean.PushPop

open DyNetKAT.NetKAT KATLean

variable {schema : PacketSchema} {Symbol : Type}

def opSem (op : TraceOp Symbol) : Rel (State schema Symbol) :=
  denote (embedOp op)

/-- Interpret a trace from left to right with the existing StacKAT primitives. -/
def wordSem : Word Symbol → Rel (State schema Symbol)
  | [] => 1
  | op :: rest => opSem op * wordSem rest

@[simp] theorem wordSem_nil : wordSem (schema := schema) ([] : Word Symbol) = 1 := rfl

@[simp] theorem wordSem_singleton (op : TraceOp Symbol) :
    wordSem (schema := schema) [op] = opSem op := mul_one _

theorem wordSem_append (u v : Word Symbol) :
    wordSem (schema := schema) (u ++ v) = wordSem u * wordSem v := by
  induction u with
  | nil => simp
  | cons op u ih =>
    change opSem op * wordSem (u ++ v) = (opSem op * wordSem u) * wordSem v
    rw [ih, mul_assoc]

/-- Relational union of the effects of all member words. Membership in
the language is independent of whether the word can run on a given stack. -/
def languageSem (L : Language (TraceOp Symbol)) : Rel (State schema Symbol) :=
  ⟨fun x y => ∃ w ∈ L, (wordSem w).holds x y⟩

@[simp] theorem languageSem_zero :
    languageSem (schema := schema) (0 : Language (TraceOp Symbol)) = 0 := by
  apply Rel.ext_holds
  intro x y
  simp [languageSem]

@[simp] theorem languageSem_singleton (w : Word Symbol) :
    languageSem (schema := schema) ({w} : Language (TraceOp Symbol)) = wordSem w := by
  apply Rel.ext_holds
  intro x y
  change (∃ u, u = w ∧ (wordSem u).holds x y) ↔ _
  simp

@[simp] theorem languageSem_one :
    languageSem (schema := schema) (1 : Language (TraceOp Symbol)) = 1 :=
  (languageSem_singleton []).trans wordSem_nil

@[simp] theorem languageSem_add (L M : Language (TraceOp Symbol)) :
    languageSem (schema := schema) (L + M) = languageSem L + languageSem M := by
  apply Rel.ext_holds
  intro x y
  constructor
  · rintro ⟨w, h | h, step⟩
    · exact Or.inl ⟨w, h, step⟩
    · exact Or.inr ⟨w, h, step⟩
  · rintro (⟨w, h, step⟩ | ⟨w, h, step⟩)
    · exact ⟨w, Or.inl h, step⟩
    · exact ⟨w, Or.inr h, step⟩

@[simp] theorem languageSem_mul (L M : Language (TraceOp Symbol)) :
    languageSem (schema := schema) (L * M) = languageSem L * languageSem M := by
  apply Rel.ext_holds
  intro x y
  constructor
  · rintro ⟨w, member, step⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp member
    rw [wordSem_append] at step
    obtain ⟨z, first, last⟩ := step
    exact ⟨z, ⟨u, hu, first⟩, ⟨v, hv, last⟩⟩
  · rintro ⟨z, ⟨u, hu, first⟩, ⟨v, hv, last⟩⟩
    refine ⟨u ++ v, Language.append_mem_mul hu hv, ?_⟩
    rw [wordSem_append]
    exact ⟨z, first, last⟩

@[simp] theorem languageSem_star (L : Language (TraceOp Symbol)) :
    languageSem (schema := schema) (KStar.kstar L) = KStar.kstar (languageSem L) := by
  apply Rel.ext_holds
  intro x y
  change (∃ w ∈ KStar.kstar L, (wordSem w).holds x y) ↔
    Relation.ReflTransGen (languageSem L).holds x y
  constructor
  · rintro ⟨w, member, step⟩
    obtain ⟨words, rfl, all⟩ := Language.mem_kstar.mp member
    clear member
    induction words generalizing x with
    | nil =>
      have same : x = y := step
      subst y
      exact .refl
    | cons first rest ih =>
      change (wordSem (first ++ rest.flatten)).holds x y at step
      rw [wordSem_append] at step
      obtain ⟨z, headStep, tailSteps⟩ := step
      have tail := ih z (fun w hw => all w (List.mem_cons_of_mem _ hw)) tailSteps
      exact tail.head ⟨first, all first List.mem_cons_self, headStep⟩
  · intro path
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], Language.nil_mem_kstar L, rfl⟩
    | head first _ ih =>
      obtain ⟨u, hu, firstStep⟩ := first
      obtain ⟨v, hv, restSteps⟩ := ih
      obtain ⟨words, rfl, all⟩ := Language.mem_kstar.mp hv
      refine ⟨u ++ words.flatten, ⟨u :: words, rfl, List.forall_mem_cons.mpr ⟨hu, all⟩⟩, ?_⟩
      rw [wordSem_append]
      exact ⟨_, firstStep, restSteps⟩

theorem wordSem_preserves_header (w : Word Symbol) {x y : State schema Symbol}
    (step : (wordSem w).holds x y) : x.1 = y.1 := by
  induction w generalizing x with
  | nil => exact congrArg Prod.fst (show x = y from step)
  | cons op w ih =>
    obtain ⟨z, first, rest⟩ := step
    have same : x.1 = z.1 := by
      cases op with
      | push v => exact (congrArg Prod.fst ((denote_push v x z).mp first)).symm
      | pop v =>
        have equal := (denote_pop v x z).mp first
        have head := congrArg Prod.fst equal
        exact head
    exact same.trans (ih rest)

end StacKATLean.PushPop
