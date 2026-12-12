import StacKATLean.PushPop.SemanticCompleteness

namespace StacKATLean.PushPop

open DyNetKAT.NetKAT KATLean Relation

variable {Symbol : Type} {schema : PacketSchema}

-- Empty and epsilon languages under the exact-stack semantics.
private theorem canonical_zero : canonicalLanguage (0 : Language (TraceOp Symbol)) = 0 := by
  apply Language.ext
  intro w
  constructor
  · rintro ⟨_,⟨⟨_,bad,_⟩,_⟩,_⟩
    exact bad
  · exact False.elim

example : exactStackSem (canonicalLanguage (0 : Language (TraceOp Symbol))) = 0 := by
  rw [canonical_zero]
  rfl

example (s t : List Symbol) : (exactStackSem (canonicalLanguage (1 : Language (TraceOp Symbol)))).holds
    s t ↔ s = t := by
  rw [← exactStateSem_emptyHeader, ← lemma_3_10, ← lemma_3_9, languageSem_one, Rel.one_holds]
  exact ⟨congrArg Prod.snd, fun h => Prod.ext rfl h⟩

-- Pure pops and pure pushes, including empty input or output.
example (s : List Symbol) (p : schema.Packet) :
    (wordSem (s.map TraceOp.pop)).holds (p,s) (p,[]) :=
  (wordSem_pops _ _ _).mpr ⟨rfl, (List.append_nil _).symm⟩

example (s : List Symbol) (p : schema.Packet) :
    (wordSem (s.reverse.map TraceOp.push)).holds (p,[]) (p,s) :=
  (wordSem_pushes _ _ _).mpr ⟨rfl, (List.append_nil _).symm⟩

-- Equal and unequal block lengths. Push letters are written bottom first.
example : stackWord [1,2] [3,4] = ([.pop 1,.pop 2,.push 4,.push 3] : Word Nat) := rfl
example : stackWord [1,2] [3] = ([.pop 1,.pop 2,.push 3] : Word Nat) := rfl

example (p : schema.Packet) (s t residual : List Symbol) :
    (wordSem (stackWord s t)).holds (p,s ++ residual) (p,t ++ residual) :=
  (wordSem_stackWord _ _ _ _).mpr ⟨rfl,residual,rfl,rfl⟩

-- The singleton word consumes two and writes one, preserving a suffix
-- with several values including a repeat. The exact witness consumes it too.
private def unequalSeed : Language (TraceOp Nat) := {stackWord [1,2] [3]}

example :
    (languageSem unequalSeed).holds (emptyHeader,[1,2,7,5,7]) (emptyHeader,[3,7,5,7]) ∧
    (exactStackSem (canonicalLanguage unequalSeed)).holds [1,2,7,5,7] [3,7,5,7] := by
  have run : (languageSem unequalSeed).holds (emptyHeader,[1,2,7,5,7]) (emptyHeader,[3,7,5,7]) :=
    ⟨_,rfl,(wordSem_stackWord [1,2] [3] _ _).mpr ⟨rfl,[7,5,7],rfl,rfl⟩⟩
  refine ⟨run,(exactStateSem_emptyHeader _ _ _).mp ?_⟩
  rw [← lemma_3_10, ← lemma_3_9]
  exact run

-- Two chronological insertion orders from epsilon give different
-- words. The residual stack fixes which order a particular execution needs.
example (a b : Symbol) (different : a ≠ b) :
    Insertions [] (stackWord [a,b] [a,b]) ∧
    Insertions [] (stackWord [b,a] [b,a]) ∧
    stackWord [a,b] [a,b] ≠ stackWord [b,a] [b,a] := by
  refine ⟨insertions_stackWord_suffix [] [] [a,b],insertions_stackWord_suffix [] [] [b,a],?_⟩
  intro h
  have same : ([a,b],[a,b]) = ([b,a],[b,a]) := stackWord_injective h
  exact different (List.cons.inj (congrArg Prod.fst same)).1

-- Invalid mismatching traces contribute nothing to the canonical language.
example (a b : Symbol) (different : a ≠ b) :
    canonicalLanguage ({[.push a,.pop b]} : Language (TraceOp Symbol)) = canonicalLanguage 0 := by
  apply (languageSem_eq_iff_canonical emptyHeader _ _).mp
  rw [languageSem_singleton,languageSem_zero]
  exact wordSem_mismatch_context [] [] different

-- Epsilon and the union of epsilon with a guarded identity have different
-- raw representations and equal semantics, hence identical canonical languages.
example (v : Symbol) :
    let L : Language (TraceOp Symbol) := {[.pop v,.push v]}
    (L + 1 ≠ 1) ∧ canonicalLanguage (L + 1) = canonicalLanguage 1 := by
  dsimp only
  constructor
  · intro eq
    have mem : [TraceOp.pop v,.push v] ∈ ({[.pop v,.push v]} : Language (TraceOp Symbol)) + 1 :=
      Or.inl rfl
    rw [eq,Language.mem_one] at mem
    contradiction
  · apply (languageSem_eq_iff_canonical emptyHeader _ _).mp
    rw [languageSem_add,languageSem_one,languageSem_singleton]
    apply (KATLean.order_iff_add _ _).mp
    change opSem (.pop v) * (opSem (.push v) * 1) ≤ _
    rw [mul_one]
    exact pop_push_le_one v

private def pushPop (a : Symbol) : Program Symbol := .seq (.push a) (.pop a)
private def popPush (a : Symbol) : Program Symbol := .seq (.pop a) (.push a)

example (a : Symbol) :
    traceLanguage (pushPop a) ≠ traceLanguage .one ∧
    Equivalent (embedPushPop (schema := emptyHeaderSchema) (pushPop a)) (embedPushPop .one) ∧
    canonicalLanguage (traceLanguage (pushPop a)) = canonicalLanguage (traceLanguage .one) := by
  have same : Equivalent (embedPushPop (schema := emptyHeaderSchema) (pushPop a)) (embedPushPop .one) :=
    push_pop a
  refine ⟨?_,same,(theorem_3_7_empty_header _ _).mp same⟩
  intro eq
  have mem : ([] : Word Symbol) ∈ traceLanguage (.one : Program Symbol) := Language.nil_mem_one
  rw [← eq, pushPop, traceLanguage_seq, traceLanguage_push, traceLanguage_pop] at mem
  obtain ⟨_,rfl,_,rfl,bad⟩ := Language.mem_mul.mp mem
  contradiction

private theorem popPush_not_identity (a : Symbol) :
    ¬ Equivalent (embedPushPop (schema := emptyHeaderSchema) (popPush a)) (embedPushPop .one) := by
  intro eq
  have idRun : (denote (embedPushPop (.one : Program Symbol))).holds
      (emptyHeader,[]) (emptyHeader,[]) := rfl
  change denote (embedPushPop (schema := emptyHeaderSchema) (popPush a)) =
    denote (embedPushPop .one) at eq
  rw [← eq] at idRun
  obtain ⟨_,tail,bad⟩ := (pop_push_holds a (emptyHeader,[]) (emptyHeader,[])).mp idRun
  contradiction

example (a : Symbol) :
    ¬ Equivalent (embedPushPop (schema := emptyHeaderSchema) (popPush a)) (embedPushPop .one) ∧
    canonicalLanguage (traceLanguage (popPush a)) ≠ canonicalLanguage (traceLanguage .one) :=
  ⟨popPush_not_identity a, fun eq => popPush_not_identity a ((theorem_3_7_empty_header _ _).mpr eq)⟩

-- A schema with no possible header cannot reflect stack behavior.
private def noHeaderSchema : PacketSchema := PacketSchema.ofFields Unit (fun _ => Empty)

example :
    Equivalent (embedPushPop (schema := noHeaderSchema) (.zero : Program Nat)) (embedPushPop .one) ∧
    canonicalLanguage (traceLanguage (.zero : Program Nat)) ≠ canonicalLanguage (traceLanguage .one) := by
  constructor
  · apply Rel.ext_holds
    intro x _
    exact nomatch (show Empty from x.1 ())
  · intro eq
    rw [traceLanguage_zero,traceLanguage_one,canonical_zero] at eq
    have mem : (exactStackSem (canonicalLanguage (1 : Language (TraceOp Nat)))).holds [] [] := by
      rw [← exactStateSem_emptyHeader, ← lemma_3_10, ← lemma_3_9, languageSem_one]
      rfl
    rw [← eq] at mem
    exact mem

-- Use a genuine finite domain for the implementation-facing result.
private inductive Value | a | b deriving DecidableEq, Fintype

example :
    (poppushCanonicalAutomaton (compileNFA (pushPop Value.a))).language =
      (poppushCanonicalAutomaton (compileNFA (.one : Program Value))).language :=
  (equivalent_iff_canonicalAutomata (schema := emptyHeaderSchema) _ _).mp (push_pop Value.a)

example :
    (poppushCanonicalAutomaton (compileNFA (popPush Value.a))).language ≠
      (poppushCanonicalAutomaton (compileNFA (.one : Program Value))).language :=
  fun eq => popPush_not_identity Value.a
    ((equivalent_iff_canonicalAutomata (schema := emptyHeaderSchema) _ _).mpr eq)

#print axioms exactStackSem
#print axioms exactStateSem
#print axioms wordSem_stackWord
#print axioms stackWord_injective
#print axioms insertions_stackWord_suffix
#print axioms lemma_3_9
#print axioms lemma_3_10
#print axioms lemma_3_11
#print axioms theorem_3_7
#print axioms theorem_3_7_empty_header
#print axioms equivalent_iff_zippedCanonical
#print axioms equivalent_iff_canonicalAutomata

end StacKATLean.PushPop
