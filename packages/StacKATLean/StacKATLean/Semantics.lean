import KATLean.Relation
import NetKATLean.Core.Packet

/-! The syntax and relational model of StacKAT (Jacobs et al., PLDI 2025,
Figure 1 and §2), with dependent header fields and a separate stack alphabet. -/

namespace StacKATLean

open DyNetKAT.NetKAT KATLean

inductive Program (schema : PacketSchema) (Symbol : Type)
  | drop
  | id
  | test (f : schema.Field) (v : schema.Value f)
  | assign (f : schema.Field) (v : schema.Value f)
  | push (v : Symbol)
  | pop (v : Symbol)
  | union (p q : Program schema Symbol)
  | seq (p q : Program schema Symbol)
  | star (p : Program schema Symbol)

abbrev State (schema : PacketSchema) (Symbol : Type) := schema.Packet × List Symbol

variable {schema : PacketSchema} {Symbol : Type}

/-- A stack is a finite list with no length bound. The first element is its top. -/
def denote : Program schema Symbol → Rel (State schema Symbol)
  | .drop => 0
  | .id => 1
  | .test f v => Rel.test {x | x.1 f = v}
  | .assign f v => Rel.action fun x => (schema.model.update f v x.1, x.2)
  | .push v => Rel.action fun x => (x.1, v :: x.2)
  | .pop v => ⟨fun x y => x = (y.1, v :: y.2)⟩
  | .union p q => denote p + denote q
  | .seq p q => denote p * denote q
  | .star p => KStar.kstar (denote p)

@[simp] theorem denote_drop (x y : State schema Symbol) :
    (denote .drop).holds x y ↔ False := Iff.rfl

@[simp] theorem denote_id (x y : State schema Symbol) :
    (denote .id).holds x y ↔ x = y := Iff.rfl

@[simp] theorem denote_test (f : schema.Field) (v : schema.Value f) (x y : State schema Symbol) :
    (denote (.test f v)).holds x y ↔ x.1 f = v ∧ x = y := Iff.rfl

@[simp] theorem denote_assign (f : schema.Field) (v : schema.Value f) (x y : State schema Symbol) :
    (denote (.assign f v)).holds x y ↔ y = (schema.model.update f v x.1, x.2) := Iff.rfl

@[simp] theorem denote_push (v : Symbol) (x y : State schema Symbol) :
    (denote (.push v)).holds x y ↔ y = (x.1, v :: x.2) := Iff.rfl

@[simp] theorem denote_pop (v : Symbol) (x y : State schema Symbol) :
    (denote (.pop v)).holds x y ↔ x = (y.1, v :: y.2) := Iff.rfl

@[simp] theorem denote_union (p q : Program schema Symbol) (x y : State schema Symbol) :
    (denote (.union p q)).holds x y ↔ (denote p).holds x y ∨ (denote q).holds x y := Iff.rfl

@[simp] theorem denote_seq (p q : Program schema Symbol) (x y : State schema Symbol) :
    (denote (.seq p q)).holds x y ↔ ∃ z, (denote p).holds x z ∧ (denote q).holds z y := Iff.rfl

@[simp] theorem denote_star (p : Program schema Symbol) (x y : State schema Symbol) :
    (denote (.star p)).holds x y ↔ Relation.ReflTransGen (denote p).holds x y := Iff.rfl

/-- Equality over every header and every stack. -/
def Equivalent (p q : Program schema Symbol) : Prop := denote p = denote q

end StacKATLean
