import StacKATLean

namespace StacKATLean

open DyNetKAT.NetKAT

variable {schema : PacketSchema}

/-! Regressions for Figure 1 semantics and for each part of the translation. -/

-- Pop matches only the top symbol and fails on an empty stack.
example (a : schema.Packet) (v w : StackSymbol schema) (s : List (StackSymbol schema))
    (different : w ≠ v) :
    (denote (.pop v)).holds (a, v :: s) (a, s) ∧
    (∀ y, ¬ (denote (.pop v)).holds (a, []) y) ∧
    (∀ y, ¬ (denote (.pop v)).holds (a, w :: s) y) := by
  simp [different]

-- Single duplication and initial histories of any size.
example (a : schema.Packet) (t : List schema.Packet) :
    (Full.denote (.dup : Full.Program schema)).holds ⟨a, t⟩ ⟨a, a :: t⟩ ∧
    (denote (translate (.dup : Full.Program schema))).holds
      (encodeHistory ⟨a, t⟩) (a, encodeSnapshot a ++ encodeTail t) :=
  ⟨rfl, (encodeHistory_iff .dup ⟨a, t⟩ ⟨a, a :: t⟩).mp rfl⟩

example (a b c : schema.Packet) :
    (denote (translate (.dup : Full.Program schema))).holds
      (encodeHistory ⟨a, []⟩) (encodeHistory ⟨a, [a]⟩) ∧
    (denote (translate (.dup : Full.Program schema))).holds
      (encodeHistory ⟨a, [b]⟩) (encodeHistory ⟨a, [a, b]⟩) ∧
    (denote (translate (.dup : Full.Program schema))).holds
      (encodeHistory ⟨a, [b, c]⟩) (encodeHistory ⟨a, [a, b, c]⟩) :=
  ⟨(encodeHistory_iff _ _ _).mp rfl, (encodeHistory_iff _ _ _).mp rfl,
    (encodeHistory_iff _ _ _).mp rfl⟩

-- The snapshot marker remains meaningful even with no fields.
example [IsEmpty schema.Field] (a : schema.Packet) :
    encodeSnapshot a = [StackSymbol.snapshotEnd] := by
  have empty : fields schema = [] := by
    cases eq : fields schema with
    | nil => rfl
    | cons f fs => exact isEmptyElim f
  simp [encodeSnapshot, empty]

-- Assignment first records the updated header.
theorem assign_dup_output (f : schema.Field) (v : schema.Value f)
    (a : schema.Packet) (s : List (StackSymbol schema)) (y : State schema (StackSymbol schema)) :
    (denote (translate (.seq (.assign1 f v) .dup))).holds (a, s) y ↔
      y = (schema.model.update f v a, encodeSnapshot (schema.model.update f v a) ++ s) := by
  simp [translate, pushSnapshot_correct]

-- Duplication first records the old header.
theorem dup_assign_output (f : schema.Field) (v : schema.Value f)
    (a : schema.Packet) (s : List (StackSymbol schema)) (y : State schema (StackSymbol schema)) :
    (denote (translate (.seq .dup (.assign1 f v)))).holds (a, s) y ↔
      y = (schema.model.update f v a, encodeSnapshot a ++ s) := by
  simp [translate, pushSnapshot_correct]

example (f : schema.Field) (v : schema.Value f) (a : schema.Packet) :
    schema.model.update f v a f = v := by
  rw [← schema.lookup_eq f (schema.model.update f v a)]
  exact schema.model.lookup_update f v a

-- Three consecutive pushes and an arbitrary suffix.
example (a : schema.Packet) (s : List (StackSymbol schema)) (y : State schema (StackSymbol schema)) :
    (denote (translate (.seq .dup (.seq .dup .dup) : Full.Program schema))).holds (a, s) y ↔
      y = (a, encodeTail [a, a, a] ++ s) := by
  simp [translate, pushSnapshot_correct, List.append_assoc]

-- Distinct field writes before the snapshots expose their stack order.
example (f : schema.Field) (v w : schema.Value f) (a : schema.Packet)
    (s : List (StackSymbol schema)) (y : State schema (StackSymbol schema)) :
    (denote (translate (.seq (.seq (.assign1 f v) .dup) (.seq (.assign1 f w) .dup)))).holds
      (a, s) y ↔ y = (schema.model.update f w a,
        encodeTail [schema.model.update f w a, schema.model.update f v a] ++ s) := by
  change (denote (.seq (translate (.seq (.assign1 f v) .dup))
    (translate (.seq (.assign1 f w) .dup)))).holds (a, s) y ↔ _
  rw [denote_seq]
  constructor
  · rintro ⟨mid, first, last⟩
    rcases (assign_dup_output f v a s mid).mp first with rfl
    have output := (assign_dup_output f w _ _ y).mp last
    simpa [schema.model.update_overwrite, List.append_assoc] using output
  · intro output
    refine ⟨_, (assign_dup_output f v a s _).mpr rfl, (assign_dup_output f w _ _ y).mpr ?_⟩
    simpa [schema.model.update_overwrite, List.append_assoc] using output

-- Each iteration traverses both the sequence and the nondeterministic choice.
example (a : schema.Packet) (t : List schema.Packet) (s : List (StackSymbol schema)) (n : Nat) :
    (Full.denote (.star (.seq (.union .drop .dup) .id) : Full.Program schema)).holds
        ⟨a, t⟩ ⟨a, List.replicate n a ++ t⟩ ∧
    (denote (translate (.star (.seq (.union .drop .dup) .id) : Full.Program schema))).holds
        (a, s) (a, encodeTail (List.replicate n a) ++ s) := by
  have step : (Full.denote (.star (.seq (.union .drop .dup) .id) : Full.Program schema)).holds
      ⟨a, t⟩ ⟨a, List.replicate n a ++ t⟩ :=
    Relation.ReflTransGen.mono (fun _ k dup => ⟨k, Or.inr dup, rfl⟩)
      (Full.dup_star_replicate ⟨a, t⟩ n)
  exact ⟨step, (suffix_iff _ _ _ _ _ _).mp step⟩

-- A lone end marker cannot encode a snapshot at a nonempty schema.
example (f : schema.Field) (a : schema.Packet) :
    (∀ t : List schema.Packet, encodeTail t ≠ [StackSymbol.snapshotEnd]) ∧
    (denote (translate (.dup : Full.Program schema))).holds
      (a, [StackSymbol.snapshotEnd]) (a, encodeSnapshot a ++ [StackSymbol.snapshotEnd]) := by
  refine ⟨?_, (pushSnapshot_correct _ _).mpr rfl⟩
  intro t eq
  cases t with
  | nil => contradiction
  | cons p t =>
    have len := congrArg List.length eq
    simp at len
    have nonempty := List.length_pos_of_mem (mem_fields f)
    omega

-- Assignment–duplication–assignment differs from a single assignment.
example (f : schema.Field) (v w : schema.Value f) (a : schema.Packet)
    (t : List schema.Packet) (s : List (StackSymbol schema)) :
    let p : Full.Program schema := .seq (.seq (.assign1 f v) .dup) (.assign1 f w)
    let q : Full.Program schema := .assign1 f w
    let b := schema.model.update f w a
    let g : List schema.Packet := [schema.model.update f v a]
    (Full.denote p).holds ⟨a, t⟩ ⟨b, g ++ t⟩ ∧
    (Full.denote q).holds ⟨a, t⟩ ⟨b, t⟩ ∧
    ¬ (Full.denote q).holds ⟨a, t⟩ ⟨b, g ++ t⟩ ∧
    (denote (translate p)).holds (a, s) (b, encodeTail g ++ s) ∧
    (denote (translate q)).holds (a, s) (b, s) ∧
    ¬ (denote (translate q)).holds (a, s) (b, encodeTail g ++ s) := by
  dsimp only
  have overwrite := schema.model.update_overwrite f v w a
  have reach :
      (denote (translate (.seq (.seq (.assign1 f v) .dup) (.assign1 f w)))).holds
        (a, s) (schema.model.update f w a, encodeTail [schema.model.update f v a] ++ s) := by
    simp [denote_seq, assign_dup_output, translate, pushSnapshot_correct, overwrite]
  have noSource :
      ¬ (Full.denote (.assign1 f w)).holds ⟨a, t⟩
        ⟨schema.model.update f w a, ((schema.model.update f v a : schema.Packet) :: t)⟩ := by
    intro eq
    have len := congrArg (fun h : History schema.Packet => h.tail.length) eq
    simp at len
  refine ⟨(suffix_iff _ _ _ _ _ _).mpr reach, rfl, noSource, reach, rfl, ?_⟩
  exact fun step => noSource ((suffix_iff _ _ _ _ _ _).mpr step)

-- A predicate exercising all six constructors, including nested negation.
example (f : schema.Field) (v w : schema.Value f) (a : schema.Packet)
    (s : List (StackSymbol schema)) (y : State schema (StackSymbol schema)) :
    let pred : Predicate schema := .pNot (.pOr .pFalse
      (.pAnd .pTrue (.pAnd (.pFieldEq ⟨f, v⟩) (.pNot (.pFieldEq ⟨f, w⟩)))))
    (denote (translate (.test pred))).holds (a, s) y ↔
      (a f = v → a f = w) ∧ (a, s) = y := by
  dsimp only
  change (denote (compilePredicate _ true)).holds (a, s) y ↔ _
  rw [compilePredicate_correct _ _ _ _ []]
  simp [satHistory]

example (p a : schema.Packet) (s : List (StackSymbol schema)) :
    (denote (translate (.completeTest p))).holds (a, s) (a, s) ↔ a = p := by
  rw [translate, compileCompleteTest_correct, holdsComplete_iff_eq]
  simp

-- The three structural equations are usable through the public import.
example (p q : Full.Program schema) :
    translate (.union p q) = .union (translate p) (translate q) ∧
    translate (.seq p q) = .seq (translate p) (translate q) ∧
    translate (.star p) = .star (translate p) :=
  ⟨translate_union p q, translate_seq p q, translate_star p⟩

#print axioms StackSymbol.instFintype
#print axioms StackSymbol.instDecidableEq
#print axioms denote_pop
#print axioms encodeSnapshot_boundary
#print axioms snapshot_split
#print axioms encodeSnapshot_injective
#print axioms encodeTail_injective
#print axioms encodeHistory_injective
#print axioms compilePredicate_correct
#print axioms compileCompleteTest_correct
#print axioms pushField_correct
#print axioms pushSnapshot_correct
#print axioms translate_popFree
#print axioms popFree_suffix_iff
#print axioms source_output
#print axioms target_output
#print axioms suffix_iff
#print axioms encodeHistory_iff
#print axioms translate_equivalent_iff

end StacKATLean
