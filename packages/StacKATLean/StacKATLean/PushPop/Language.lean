import Mathlib.Computability.RegularExpressions
import StacKATLean.PushPop.Syntax

namespace StacKATLean.PushPop

variable {Symbol : Type}

deriving instance Fintype for TraceOp

/-- The regular expression for the raw traces of a pure program. This
interface can feed a future automata construction directly. -/
def toRegex : Program Symbol → RegularExpression (TraceOp Symbol)
  | .zero => 0
  | .one => 1
  | .push v => .char (.push v)
  | .pop v => .char (.pop v)
  | .union p q => toRegex p + toRegex q
  | .seq p q => toRegex p * toRegex q
  | .star p => .star (toRegex p)

/-- The paper's raw language L(e), formed independently of execution. -/
def traceLanguage (p : Program Symbol) : Language (TraceOp Symbol) :=
  (toRegex p).matches'

@[simp] theorem traceLanguage_zero : traceLanguage (.zero : Program Symbol) = 0 := rfl
@[simp] theorem traceLanguage_one : traceLanguage (.one : Program Symbol) = 1 := rfl
@[simp] theorem traceLanguage_push (v : Symbol) : traceLanguage (.push v) = {[.push v]} := rfl
@[simp] theorem traceLanguage_pop (v : Symbol) : traceLanguage (.pop v) = {[.pop v]} := rfl

@[simp] theorem traceLanguage_union (p q : Program Symbol) :
    traceLanguage (.union p q) = traceLanguage p + traceLanguage q := rfl

@[simp] theorem traceLanguage_seq (p q : Program Symbol) :
    traceLanguage (.seq p q) = traceLanguage p * traceLanguage q := rfl

@[simp] theorem traceLanguage_star (p : Program Symbol) :
    traceLanguage (.star p) = KStar.kstar (traceLanguage p) := rfl

end StacKATLean.PushPop
