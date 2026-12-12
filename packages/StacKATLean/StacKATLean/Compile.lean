import StacKATLean.Encoding

namespace StacKATLean

open DyNetKAT.NetKAT

noncomputable section

variable {schema : PacketSchema}

/-- StacKAT specialized to the alphabet used by the history translation. -/
abbrev Target (schema : PacketSchema) := Program schema (StackSymbol schema)

private def choice {A : Type} (xs : List A) (branch : A → Target schema) : Target schema :=
  xs.foldr (fun a rest => .union (branch a) rest) .drop

private theorem choice_correct {A : Type} (xs : List A) (branch : A → Target schema)
    (x y : State schema (StackSymbol schema)) :
    (denote (choice xs branch)).holds x y ↔ ∃ a ∈ xs, (denote (branch a)).holds x y := by
  induction xs with
  | nil => simp [choice]
  | cons a xs ih =>
    change ((denote (branch a)).holds x y ∨ (denote (choice xs branch)).holds x y) ↔ _
    rw [ih]
    simp only [List.mem_cons]
    constructor
    · rintro (step | ⟨b, hb, step⟩)
      · exact ⟨a, Or.inl rfl, step⟩
      · exact ⟨b, Or.inr hb, step⟩
    · rintro ⟨b, rfl | hb, step⟩
      · exact Or.inl step
      · exact Or.inr ⟨b, hb, step⟩

/-- Finite dispatch on the actual value of one field, as in StacKAT §2. -/
def pushField (f : schema.Field) : Target schema :=
  choice (values f) fun v => .seq (.test f v) (.push (.fieldValue f v))

theorem pushField_correct (f : schema.Field) (x y : State schema (StackSymbol schema)) :
    (denote (pushField f)).holds x y ↔ y = (x.1, StackSymbol.fieldValue f (x.1 f) :: x.2) := by
  rw [pushField, choice_correct]
  simp only [mem_values, true_and, denote_seq, denote_test, denote_push]
  constructor
  · rintro ⟨v, _, ⟨rfl, rfl⟩, rfl⟩
    rfl
  · rintro rfl
    exact ⟨x.1 f, x, ⟨rfl, rfl⟩, rfl⟩

/-- Process the end marker first, then push fields in reverse execution order. -/
private def pushFields : List schema.Field → Target schema
  | [] => .push .snapshotEnd
  | f :: fs => .seq (pushFields fs) (pushField f)

private theorem pushFields_correct (fs : List schema.Field)
    (x y : State schema (StackSymbol schema)) :
    (denote (pushFields fs)).holds x y ↔
      y = (x.1, fs.map (fun f => StackSymbol.fieldValue f (x.1 f)) ++
        StackSymbol.snapshotEnd :: x.2) := by
  induction fs generalizing y with
  | nil => rfl
  | cons f fs ih =>
    simp only [pushFields, denote_seq, ih, pushField_correct, List.map_cons, List.cons_append]
    constructor
    · rintro ⟨_, rfl, rfl⟩
      rfl
    · intro eq
      exact ⟨_, rfl, eq⟩

def pushSnapshot : Target schema := pushFields (fields schema)

theorem pushSnapshot_correct (x y : State schema (StackSymbol schema)) :
    (denote (pushSnapshot : Target schema)).holds x y ↔
      y = (x.1, encodeSnapshot x.1 ++ x.2) := by
  simpa [pushSnapshot, encodeSnapshot, List.append_assoc] using
    pushFields_correct (fields schema) x y

private def notField (f : schema.Field) (v : schema.Value f) : Target schema :=
  letI := schema.valueEq f
  choice ((values f).filter (· ≠ v)) (.test f)

private theorem notField_correct (f : schema.Field) (v : schema.Value f)
    (x y : State schema (StackSymbol schema)) :
    (denote (notField f v)).holds x y ↔ x.1 f ≠ v ∧ x = y := by
  letI := schema.valueEq f
  rw [notField, choice_correct]
  simp only [List.mem_filter, mem_values, decide_eq_true_eq, true_and, denote_test]
  constructor
  · rintro ⟨_, ne, rfl, rfl⟩
    exact ⟨ne, rfl⟩
  · rintro ⟨ne, rfl⟩
    exact ⟨x.1 f, ne, rfl, rfl⟩

/-- Compile a Boolean predicate with the requested polarity. Negative
atomic tests enumerate only one field's values. De Morgan duality handles
compound negation without introducing a new StacKAT constructor. -/
def compilePredicate : Predicate schema → Bool → Target schema
  | .pFalse, pos => if pos then .drop else .id
  | .pTrue, pos => if pos then .id else .drop
  | .pFieldEq a, pos => if pos then .test a.field a.value else notField a.field a.value
  | .pAnd a b, pos =>
    if pos then .seq (compilePredicate a true) (compilePredicate b true)
    else .union (compilePredicate a false) (compilePredicate b false)
  | .pOr a b, pos =>
    if pos then .union (compilePredicate a true) (compilePredicate b true)
    else .seq (compilePredicate a false) (compilePredicate b false)
  | .pNot a, pos => compilePredicate a (!pos)

theorem compilePredicate_correct (a : Predicate schema) (pos : Bool)
    (x y : State schema (StackSymbol schema)) (t : List schema.Packet) :
    (denote (compilePredicate a pos)).holds x y ↔
      (if pos then satHistory a ⟨x.1, t⟩ else ¬ satHistory a ⟨x.1, t⟩) ∧ x = y := by
  classical
  induction a generalizing pos x y with
  | pFalse | pTrue => cases pos <;> simp [compilePredicate, satHistory]
  | pFieldEq a => cases pos <;> simp [compilePredicate, satHistory, notField_correct]
  | pAnd a b ha hb | pOr a b ha hb =>
    cases pos <;>
      simp [compilePredicate, satHistory, ha, hb, and_assoc, and_left_comm, and_or_right,
        not_and_or, not_or]; tauto
  | pNot a ih => cases pos <;> simp [compilePredicate, satHistory, ih]

private def testFields (p : schema.Packet) : List schema.Field → Target schema
  | [] => .id
  | f :: fs => .seq (.test f (p f)) (testFields p fs)

private theorem testFields_correct (p : schema.Packet) (fs : List schema.Field)
    (x y : State schema (StackSymbol schema)) :
    (denote (testFields p fs)).holds x y ↔ (∀ f ∈ fs, p f = x.1 f) ∧ x = y := by
  induction fs with
  | nil => simp [testFields]
  | cons f fs ih =>
    simp [testFields, ih, List.forall_mem_cons, and_assoc, show (x.1 f = p f ↔ p f = x.1 f) from eq_comm]

def compileCompleteTest (p : schema.Packet) : Target schema := testFields p (fields schema)

theorem compileCompleteTest_correct (p : schema.Packet)
    (x y : State schema (StackSymbol schema)) :
    (denote (compileCompleteTest p)).holds x y ↔ holdsComplete p x.1 ∧ x = y := by
  simp [compileCompleteTest, testFields_correct, mem_fields, holdsComplete]

def translate : Full.Program schema → Target schema
  | .drop => .drop
  | .id => .id
  | .test a => compilePredicate a true
  | .completeTest p => compileCompleteTest p
  | .assign1 f v => .assign f v
  | .union p q => .union (translate p) (translate q)
  | .seq p q => .seq (translate p) (translate q)
  | .star p => .star (translate p)
  | .dup => pushSnapshot

@[simp] theorem translate_union (p q : Full.Program schema) :
    translate (.union p q) = .union (translate p) (translate q) := rfl

@[simp] theorem translate_seq (p q : Full.Program schema) :
    translate (.seq p q) = .seq (translate p) (translate q) := rfl

@[simp] theorem translate_star (p : Full.Program schema) :
    translate (.star p) = .star (translate p) := rfl

/-- Syntactic absence of pop instructions, including under iteration. -/
def PopFree {Symbol : Type} : Program schema Symbol → Prop
  | .pop _ => False
  | .union p q | .seq p q => PopFree p ∧ PopFree q
  | .star p => PopFree p
  | _ => True

private theorem choice_popFree {A : Type} (xs : List A) (branch : A → Target schema)
    (h : ∀ a, PopFree (branch a)) : PopFree (choice xs branch) := by
  induction xs with
  | nil => trivial
  | cons a xs ih => exact ⟨h a, ih⟩

private theorem pushFields_popFree (fs : List schema.Field) : PopFree (pushFields fs) := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    exact ⟨ih, choice_popFree _ _ (fun _ => ⟨trivial, trivial⟩)⟩

private theorem compilePredicate_popFree (a : Predicate schema) (pos : Bool) :
    PopFree (compilePredicate a pos) := by
  induction a generalizing pos with
  | pFalse | pTrue => cases pos <;> trivial
  | pFieldEq a =>
    cases pos
    · exact choice_popFree _ _ (fun _ => trivial)
    · trivial
  | pAnd a b ha hb | pOr a b ha hb =>
    cases pos
    · exact ⟨ha false, hb false⟩
    · exact ⟨ha true, hb true⟩
  | pNot a ih => exact ih (!pos)

private theorem testFields_popFree (p : schema.Packet) (fs : List schema.Field) :
    PopFree (testFields p fs) := by
  induction fs with
  | nil => trivial
  | cons f fs ih => exact ⟨trivial, ih⟩

theorem translate_popFree (p : Full.Program schema) : PopFree (translate p) := by
  induction p with
  | drop | id | assign1 => trivial
  | test a => exact compilePredicate_popFree a true
  | completeTest p => exact testFields_popFree p _
  | dup => exact pushFields_popFree _
  | union p q hp hq | seq p q hp hq => exact ⟨hp, hq⟩
  | star p ih => exact ih

end

end StacKATLean
