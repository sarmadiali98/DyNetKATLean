import StacKATLean.PushPop
import StacKATLean.Encoding

namespace StacKATLean.PushPop

open DyNetKAT.NetKAT KATLean

variable {schema : PacketSchema} {Symbol : Type}

example (x y : State schema Symbol) : (wordSem []).holds x y ↔ x = y := Iff.rfl

example (a : schema.Packet) (v : Symbol) (y : State schema Symbol) :
    ¬ (wordSem [.pop v]).holds (a, []) y := by
  simp [opSem, embedOp]

example (a : schema.Packet) (v w : Symbol) (s : List Symbol)
    (y : State schema Symbol) (different : w ≠ v) :
    ¬ (wordSem [.pop v]).holds (a, w :: s) y := by
  simp [opSem, embedOp, different]

example (a : schema.Packet) (u v : Symbol) (s : List Symbol) (y : State schema Symbol) :
    (wordSem [.push u, .push v]).holds (a, s) y ↔ y = (a, v :: u :: s) := by
  change (∃ z, z = (a, u :: s) ∧ (wordSem [.push v]).holds z y) ↔ _
  simp [opSem, embedOp]

/-- Every length of initial stack prefix can be consumed, top first. -/
theorem pop_prefix (a : schema.Packet) (prefixStack suffix : List Symbol)
    (y : State schema Symbol) :
    (wordSem (prefixStack.map TraceOp.pop)).holds (a, prefixStack ++ suffix) y ↔
      y = (a, suffix) := by
  induction prefixStack with
  | nil => exact eq_comm
  | cons v rest ih =>
    change (∃ z : State schema Symbol, (a, v :: (rest ++ suffix)) = (z.1, v :: z.2) ∧
      (wordSem (rest.map TraceOp.pop)).holds z y) ↔ _
    constructor
    · rintro ⟨⟨b, s⟩, eq, steps⟩
      have ⟨head, stack⟩ := Prod.mk.inj eq
      have same := (List.cons.inj stack).2
      have mid : (b, s) = (a, rest ++ suffix) := Prod.ext head.symm same.symm
      rw [mid] at steps
      exact ih.mp steps
    · intro eq
      exact ⟨(a, rest ++ suffix), rfl, ih.mpr eq⟩

example (a : schema.Packet) (s t : List Symbol) (v : Symbol) (y : State schema Symbol) :
    (wordSem (s.map TraceOp.pop ++ [.push v])).holds (a, s ++ t) y ↔ y = (a, v :: t) := by
  rw [wordSem_append, Rel.mul_holds]
  simp [pop_prefix, opSem, embedOp]

example (a : schema.Packet) (v w : Symbol) (s : List Symbol) (y : State schema Symbol) :
    (denote (embedPushPop (.union (.push v) (.push w)))).holds (a, s) y ↔
      y = (a, v :: s) ∨ y = (a, w :: s) := Iff.rfl

example (a : schema.Packet) (v : Symbol) (s : List Symbol) (n : Nat) :
    (denote (embedPushPop (.star (.push v)))).holds (a, s) (a, List.replicate n v ++ s) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    refine Relation.ReflTransGen.tail ih ?_
    change (a, List.replicate (n + 1) v ++ s) = (a, v :: (List.replicate n v ++ s))
    rw [List.replicate_succ]
    rfl

example (v : Symbol) (n : Nat) :
    (List.replicate n [TraceOp.push v]).flatten ∈ traceLanguage (.star (.push v)) := by
  rw [traceLanguage_star]
  apply Language.join_mem_kstar
  intro w member
  rw [traceLanguage_push]
  exact List.eq_of_mem_replicate member

example (a : schema.Packet) (v w : Symbol) (s : List Symbol) :
    let p : Program Symbol := .star (.seq (.union (.pop v) .one) (.push w))
    (denote (embedPushPop p)).holds (a, v :: s) (a, w :: w :: s) ∧
    (languageSem (traceLanguage p)).holds (a, v :: s) (a, w :: w :: s) := by
  dsimp only
  have first : (denote (embedPushPop (.seq (.union (.pop v) .one) (.push w)))).holds
      (a, v :: s) (a, w :: s) := ⟨(a, s), Or.inl rfl, rfl⟩
  have next : (denote (embedPushPop (.seq (.union (.pop v) .one) (.push w)))).holds
      (a, w :: s) (a, w :: w :: s) := ⟨(a, w :: s), Or.inr rfl, rfl⟩
  have run := (Relation.ReflTransGen.single first).tail next
  refine ⟨run, ?_⟩
  rw [← lemma_3_8]
  exact run

example (a : schema.Packet) (v w : Symbol) (s : List Symbol) (different : w ≠ v) :
    (denote (embedPushPop (.seq (.pop v) (.push v)))).holds (a, v :: s) (a, v :: s) ∧
    ¬ (denote (embedPushPop (.seq (.pop v) (.push v)))).holds (a, []) (a, []) ∧
    ¬ (denote (embedPushPop (.seq (.pop v) (.push v)))).holds (a, w :: s) (a, w :: s) := by
  simp [pop_push_holds, different]

/-- Different raw languages can denote exactly the same relation. -/
example (v : Symbol) :
    traceLanguage (.seq (.push v) (.pop v)) ≠ traceLanguage .one ∧
    Equivalent (embedPushPop (schema := schema) (.seq (.push v) (.pop v))) (embedPushPop .one) := by
  refine ⟨?_, push_pop v⟩
  intro eq
  have member : [] ∈ traceLanguage (.one : Program Symbol) := Language.nil_mem_one
  rw [← eq, traceLanguage_seq, traceLanguage_push, traceLanguage_pop] at member
  obtain ⟨_, rfl, _, rfl, impossible⟩ := Language.mem_mul.mp member
  contradiction

private def emptySchema : PacketSchema := PacketSchema.ofFields Empty (fun _ => Unit)
private def emptyPacket : emptySchema.Packet := fun f => nomatch f

example : Fintype (TraceOp (StackSymbol ctxSchema)) := inferInstance

example :
    (denote (embedPushPop (schema := emptySchema)
      (.seq (.pop (StackSymbol.snapshotEnd : StackSymbol emptySchema))
        (.push StackSymbol.snapshotEnd)))).holds
      (emptyPacket, [.snapshotEnd]) (emptyPacket, [.snapshotEnd]) := by
  exact (pop_push_holds _ _ _).mpr ⟨rfl, [], rfl⟩

example (a : ctxSchema.Packet) (s : List (StackSymbol ctxSchema)) :
    let v : StackSymbol ctxSchema := .fieldValue .port .v0
    (denote (embedPushPop (.seq (.pop v) (.push .snapshotEnd)))).holds
      (a, v :: s) (a, .snapshotEnd :: s) ↔
    (languageSem (traceLanguage (.seq (.pop v) (.push .snapshotEnd)))).holds
      (a, v :: s) (a, .snapshotEnd :: s) := by
  dsimp only
  rw [lemma_3_8]

#print axioms traceLanguage
#print axioms wordSem_append
#print axioms languageSem_zero
#print axioms languageSem_one
#print axioms languageSem_singleton
#print axioms languageSem_add
#print axioms languageSem_mul
#print axioms languageSem_star
#print axioms lemma_3_8
#print axioms execution_iff_trace
#print axioms preserves_header
#print axioms push_pop
#print axioms push_pop_mismatch
#print axioms pop_push_holds
#print axioms pop_push_le_one
#print axioms equivalent_of_traceLanguage_eq
#print axioms pop_prefix

end StacKATLean.PushPop
