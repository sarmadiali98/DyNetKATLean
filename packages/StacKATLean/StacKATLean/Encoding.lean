import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import NetKATLean.Full
import StacKATLean.Semantics

namespace StacKATLean

open DyNetKAT.NetKAT

/-- The end marker is none and a tagged field value is some ⟨f, v⟩. -/
def StackSymbol (schema : PacketSchema) := Option (Σ f : schema.Field, schema.Value f)

namespace StackSymbol

def snapshotEnd {schema : PacketSchema} : StackSymbol schema := none

def fieldValue {schema : PacketSchema} (f : schema.Field) (v : schema.Value f) :
    StackSymbol schema := some ⟨f, v⟩

instance (schema : PacketSchema) : DecidableEq (StackSymbol schema) :=
  letI := schema.fieldEq
  letI := schema.valueEq
  inferInstanceAs (DecidableEq (Option (Σ f : schema.Field, schema.Value f)))

instance (schema : PacketSchema) : Fintype (StackSymbol schema) :=
  letI := schema.fieldFinite
  letI := schema.valueFinite
  inferInstanceAs (Fintype (Option (Σ f : schema.Field, schema.Value f)))

@[simp] theorem fieldValue_ne_end {schema : PacketSchema} (f : schema.Field) (v : schema.Value f) :
    fieldValue f v ≠ snapshotEnd := Option.some_ne_none _

end StackSymbol

noncomputable section

/-- The fixed order is the list representative of the schema's finite
field enumeration. Encoding and compilation use the very same list. -/
def fields (schema : PacketSchema) : List schema.Field :=
  letI := schema.fieldFinite
  (Finset.univ : Finset schema.Field).toList

theorem mem_fields {schema : PacketSchema} (f : schema.Field) : f ∈ fields schema := by
  letI := schema.fieldFinite
  exact Finset.mem_toList.mpr (Finset.mem_univ f)

theorem fields_nodup (schema : PacketSchema) : (fields schema).Nodup := by
  letI := schema.fieldFinite
  exact Finset.nodup_toList _

/-- Only the value domain of one field is enumerated at a time. -/
def values {schema : PacketSchema} (f : schema.Field) : List (schema.Value f) :=
  letI := schema.valueFinite f
  (Finset.univ : Finset (schema.Value f)).toList

theorem mem_values {schema : PacketSchema} (f : schema.Field) (v : schema.Value f) :
    v ∈ values f := by
  letI := schema.valueFinite f
  exact Finset.mem_toList.mpr (Finset.mem_univ v)

variable {schema : PacketSchema}

/-- A top-first block of tagged values, followed by exactly one end marker. -/
def encodeSnapshot (p : schema.Packet) : List (StackSymbol schema) :=
  (fields schema).map (fun f => StackSymbol.fieldValue f (p f)) ++ [.snapshotEnd]

def encodeTail (t : List schema.Packet) : List (StackSymbol schema) :=
  t.flatMap encodeSnapshot

def encodeHistory (h : History schema.Packet) : State schema (StackSymbol schema) :=
  (h.head, encodeTail h.tail)

theorem encodeSnapshot_boundary (p : schema.Packet) :
    ∃ body : List (StackSymbol schema),
      StackSymbol.snapshotEnd ∉ body ∧ encodeSnapshot p = body ++ [.snapshotEnd] := by
  refine ⟨_, ?_, rfl⟩
  simp [eq_comm]

@[simp] theorem encodeSnapshot_length (p : schema.Packet) :
    (encodeSnapshot p).length = (fields schema).length + 1 := by
  simp [encodeSnapshot]

theorem encodeSnapshot_injective : Function.Injective (@encodeSnapshot schema) := by
  intro p q eq
  unfold encodeSnapshot at eq
  have same := List.map_inj_left.mp (List.append_inj_left' eq rfl)
  funext f
  have tagEq := same f (mem_fields f)
  change some (⟨f, p f⟩ : Σ f : schema.Field, schema.Value f) = some ⟨f, q f⟩ at tagEq
  simpa using tagEq

@[simp] theorem encodeTail_nil : encodeTail ([] : List schema.Packet) = [] := rfl

@[simp] theorem encodeTail_cons (p : schema.Packet) (t : List schema.Packet) :
    encodeTail (p :: t) = encodeSnapshot p ++ encodeTail t := rfl

@[simp] theorem encodeTail_append (t u : List schema.Packet) :
    encodeTail (t ++ u) = encodeTail t ++ encodeTail u := List.flatMap_append

/-- The first block and the remaining suffix are uniquely determined, even
when that suffix is an arbitrary stack. -/
theorem snapshot_split {p q : schema.Packet} {s t : List (StackSymbol schema)}
    (eq : encodeSnapshot p ++ s = encodeSnapshot q ++ t) : p = q ∧ s = t := by
  obtain ⟨block, suffix⟩ := List.append_inj eq (by simp)
  exact ⟨encodeSnapshot_injective block, suffix⟩

theorem encodeTail_injective : Function.Injective (@encodeTail schema) := by
  intro t
  induction t with
  | nil =>
    intro u eq
    cases u with
    | nil => rfl
    | cons q u =>
      have lengths := congrArg List.length eq
      simp at lengths
      omega
  | cons p t ih =>
    intro u eq
    cases u with
    | nil =>
      have lengths := congrArg List.length eq
      simp at lengths
    | cons q u =>
      obtain ⟨rfl, rest⟩ := snapshot_split eq
      rw [ih rest]

theorem encodeHistory_injective : Function.Injective (@encodeHistory schema) := by
  rintro ⟨p, t⟩ ⟨q, u⟩ eq
  have sameHead : p = q := congrArg Prod.fst eq
  have sameTail : t = u := encodeTail_injective (congrArg Prod.snd eq)
  subst q
  subst u
  rfl

end

end StacKATLean
