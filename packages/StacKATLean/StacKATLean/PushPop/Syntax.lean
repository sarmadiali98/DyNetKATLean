import StacKATLean.Semantics

namespace StacKATLean.PushPop

open DyNetKAT.NetKAT

/-- Distinguishes pushing from popping even when the symbol is the same. -/
inductive TraceOp (Symbol : Type)
  | push (v : Symbol)
  | pop (v : Symbol)
  deriving DecidableEq

abbrev Word (Symbol : Type) := List (TraceOp Symbol)

inductive Program (Symbol : Type)
  | zero
  | one
  | push (v : Symbol)
  | pop (v : Symbol)
  | union (p q : Program Symbol)
  | seq (p q : Program Symbol)
  | star (p : Program Symbol)

variable {schema : PacketSchema} {Symbol : Type}

/-- Interpret a trace letter as the corresponding existing StacKAT primitive. -/
def embedOp : TraceOp Symbol → StacKATLean.Program schema Symbol
  | .push v => .push v
  | .pop v => .pop v

def embedPushPop : Program Symbol → StacKATLean.Program schema Symbol
  | .zero => .drop
  | .one => .id
  | .push v => embedOp (.push v)
  | .pop v => embedOp (.pop v)
  | .union p q => .union (embedPushPop p) (embedPushPop q)
  | .seq p q => .seq (embedPushPop p) (embedPushPop q)
  | .star p => .star (embedPushPop p)

end StacKATLean.PushPop
