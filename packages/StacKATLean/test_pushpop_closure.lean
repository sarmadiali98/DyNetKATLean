import StacKATLean.PushPop.PushPopClosure

namespace StacKATLean.PushPop

open DyNetKAT.NetKAT Relation

private def wordProgram : Word Nat → Program Nat
  | [] => .one
  | .push v :: rest => .seq (.push v) (wordProgram rest)
  | .pop v :: rest => .seq (.pop v) (wordProgram rest)

private theorem trace_wordProgram (w : Word Nat) :
    traceLanguage (wordProgram w) = {w} := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;>
      simp only [wordProgram, traceLanguage_seq, traceLanguage_push, traceLanguage_pop, ih] <;>
      apply Language.ext <;> intro u <;>
      simp [Language.mem_mul, show ∀ (x y : Word Nat), x ∈ ({y} : Language (TraceOp Nat)) ↔ x = y
        from fun _ _ => Iff.rfl, eq_comm]

private def pair (v : Nat) : Word Nat := [.push v, .pop v]
private def nested : Word Nat := [.push 1, .push 2, .pop 2, .pop 1]
private def mixed : Word Nat := nested ++ pair 3

-- A and B. Single and nested cancellation.
#guard acceptsPushpop (compileNFA (wordProgram (pair 1))) []
#guard acceptsPushpop (compileNFA (wordProgram nested)) []

-- C. All six words in the paper's multiple-order example.
example (w : Word Nat) (hw : w ∈ [mixed, pair 1 ++ pair 3, nested, pair 3, pair 1, []]) :
    w ∈ (pushpopAutomaton (compileNFA (wordProgram mixed))).language := by
  rw [compileNFA_pushpop_correct, trace_wordProgram]
  refine ⟨mixed, rfl, ?_⟩
  have inner : Cancels mixed (pair 1 ++ pair 3) := Cancels.pair [.push 1] (.pop 1 :: pair 3) 2
  have last : Cancels mixed nested := by
    simpa [mixed, pair] using Cancels.pair nested [] 3
  have outer : Cancels (pair 1 ++ pair 3) (pair 3) := Cancels.pair [] (pair 3) 1
  have innerAfter : Cancels nested (pair 1) := Cancels.pair [.push 1] [.pop 1] 2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .refl
  · exact .single inner
  · exact .single last
  · exact (ReflTransGen.single inner).tail outer
  · exact (ReflTransGen.single last).tail innerAfter
  · exact ((ReflTransGen.single inner).tail outer).tail (Cancels.pair [] [] 3)

-- The other order reaches epsilon by first deleting the final pair.
example : Reduces mixed [] := by
  have last : Cancels mixed nested := by
    simpa [mixed, pair] using Cancels.pair nested [] 3
  have inner : Cancels nested (pair 1) := Cancels.pair [.push 1] [.pop 1] 2
  exact ((ReflTransGen.single last).tail inner).tail (Cancels.pair [] [] 1)

-- D. No epsilon acceptance for a mismatching pair. The original word remains.
private def mismatch : Word Nat := [.push 1, .pop 2]

#guard !(acceptsPushpop (compileNFA (wordProgram mismatch)) [])
#guard acceptsPushpop (compileNFA (wordProgram mismatch)) mismatch

example : pushpop (traceLanguage (wordProgram mismatch)) = traceLanguage (wordProgram mismatch) := by
  rw [trace_wordProgram]
  apply le_antisymm _ (subset_pushpop _)
  rintro w ⟨source, mem, red⟩
  change source = mismatch at mem
  subst source
  change w = mismatch
  rcases red.cases_head with eq | ⟨_, step, _⟩
  · exact eq.symm
  · generalize eq : mismatch = u at step
    cases step with
    | pair x y v =>
      have lengths := congrArg List.length eq
      simp [mismatch] at lengths
      have empty : x.length = 0 ∧ y.length = 0 := by omega
      obtain rfl := List.length_eq_zero_iff.mp empty.1
      obtain rfl := List.length_eq_zero_iff.mp empty.2
      simp [mismatch] at eq
      omega

-- E. Two pre-existing epsilon links between a matching push and pop.
private def withEpsilonChain : TraceNFA (TraceOp Nat) (Fin 5) where
  epsilon := {(1,2), (2,3)}
  labeled := {(0, .push 1, 1), (3, .pop 1, 4)}
  start := {0}
  accept := {4}

#guard decide (((0,4) : Fin 5 × Fin 5) ∈ (pushpopAutomaton withEpsilonChain).epsilon)
#guard acceptsPushpop withEpsilonChain []

-- F. The inner cancellation makes the outer shortcut available in a later round.
private def successive : TraceNFA (TraceOp Nat) (Fin 5) where
  epsilon := ∅
  labeled := {(0, .push 1, 1), (1, .push 2, 2), (2, .pop 2, 3), (3, .pop 1, 4)}
  start := {0}
  accept := {4}

private def firstRound := epsilonRound successive.toTraceGraph successive.epsilon
private def secondRound := epsilonRound successive.toTraceGraph firstRound

#guard decide (((1,3) : Fin 5 × Fin 5) ∈ secondRound)
#guard !(decide (((0,4) : Fin 5 × Fin 5) ∈ secondRound))
#guard acceptsPushpop successive []

-- G. Either branch can execute. A mismatching branch remains a raw trace.
private def alternative := Program.union (wordProgram nested) (wordProgram mismatch)

example :
    [] ∈ (pushpopAutomaton (compileNFA alternative)).language ∧
    mismatch ∈ (pushpopAutomaton (compileNFA alternative)).language := by
  rw [compileNFA_pushpop_correct, alternative, traceLanguage_union, trace_wordProgram, trace_wordProgram]
  have first : Cancels nested (pair 1) := Cancels.pair [.push 1] [.pop 1] 2
  exact ⟨⟨nested, Or.inl rfl, (ReflTransGen.single first).tail (Cancels.pair [] [] 1)⟩,
    ⟨mismatch, Or.inr rfl, .refl⟩⟩

-- H. Zero and arbitrarily many repetitions of a pair.
private def repeated := Program.star (wordProgram (pair 1))

#guard acceptsPushpop (compileNFA repeated) []
#guard acceptsPushpop (compileNFA repeated) (pair 1 ++ pair 1)

example (n : Nat) : (List.replicate n (pair 1)).flatten ∈ (pushpopAutomaton (compileNFA repeated)).language := by
  rw [compileNFA_pushpop_correct]
  apply subset_pushpop
  rw [repeated, traceLanguage_star]
  apply Language.join_mem_kstar
  intro w h
  rw [trace_wordProgram]
  exact List.eq_of_mem_replicate h

-- I. Zero and one remain empty and epsilon respectively.
#guard !(acceptsPushpop (compileNFA (Program.zero : Program Nat)) [])
#guard acceptsPushpop (compileNFA (Program.one : Program Nat)) []
#guard !(acceptsPushpop (compileNFA (Program.one : Program Nat)) [.push 1])

example : (compileNFA (Program.zero : Program Nat)).language = 0 := compileNFA_correct _
example : (compileNFA (Program.one : Program Nat)).language = 1 := compileNFA_correct _

-- J. Raw and saturated automata denote the same relation over any stack.
example {schema : PacketSchema} :
    languageSem (schema := schema) (pushpopAutomaton (compileNFA alternative)).language =
      languageSem (compileNFA alternative).language := by
  rw [lemma_3_1, languageSem_pushpop]

#print axioms TraceNFA.mem_language
#print axioms compileNFA
#print axioms compileNFA_correct
#print axioms pushpop_idem
#print axioms epsilonRound_card_lt
#print axioms saturateEpsilon
#print axioms saturateEpsilon_fixed
#print axioms saturateEpsilon_least
#print axioms pushpopAutomaton_idem
#print axioms acceptsPushpop_iff
#print axioms lemma_3_1
#print axioms wordSem_cancel_context
#print axioms languageSem_pushpop
#print axioms compileNFA_pushpop_correct
#print axioms denote_compileNFA_pushpop

end StacKATLean.PushPop
