import StacKATLean.Automata.NFAEquivalence

namespace StacKATLean.PushPop.TraceNFA

-- Nat is intentionally infinite. Search uses the finite table labels.
private def noStates : TraceNFA Nat Empty := ⟨⟨∅,∅⟩,∅,∅⟩
private def dead : TraceNFA Nat Unit := ⟨⟨∅,∅⟩,{()},∅⟩
private def epsilonOnly : TraceNFA Nat Unit := ⟨⟨∅,∅⟩,{()},{()}⟩

private def epsilonCycle : TraceNFA Nat (Fin 4) where
  start := {0}
  accept := {3}
  epsilon := {(0,1),(1,2),(2,0),(2,3)}
  labeled := ∅

-- Identical NFAs, empty support, different state types, and epsilon-only acceptance.
#guard decideNFAEquiv epsilonCycle epsilonCycle
#guard decideNFAEquiv noStates dead
#guard decide (productAlphabet epsilonCycle epsilonOnly = ∅)
#guard decideNFAEquiv epsilonCycle epsilonOnly
#guard !(decideNFAEquiv epsilonCycle dead)
#guard epsilonCycle.acceptsSubset []
#guard !(epsilonCycle.acceptsSubset [17])
#guard decide (epsilonCycle.epsilonClosure {0} = Finset.univ)
#guard decide (epsilonCycle.epsilonClosure ∅ = ∅)

private theorem word_nil_of_no_labels {Q : Type} {G : TraceGraph Nat Q}
    (empty : G.labeled = ∅) {p q : Q} {w : List Nat} (run : G.Path p w q) : w = [] := by
  induction run with
  | nil => rfl
  | silent _ _ ih => exact ih
  | letter edge _ _ =>
    rw [empty] at edge
    exact (Finset.not_mem_empty _ edge).elim

-- Independent proofs that both very different epsilon graphs denote epsilon.
private theorem epsilonCycle_language : epsilonCycle.language = 1 := by
  apply Language.ext
  intro w
  rw [mem_language, Language.mem_one]
  constructor
  · rintro ⟨p,_,q,_,path⟩
    exact word_nil_of_no_labels rfl path
  · rintro rfl
    exact ⟨0,by decide,3,by decide,
      .silent (q := 1) (by decide) (.silent (q := 2) (by decide) (.silent (by decide) (.nil _)))⟩

private theorem epsilonOnly_language : epsilonOnly.language = 1 := by
  apply Language.ext
  intro w
  rw [mem_language, Language.mem_one]
  constructor
  · rintro ⟨p,_,q,_,path⟩
    exact word_nil_of_no_labels rfl path
  · rintro rfl
    exact ⟨(),by decide,(),by decide,.nil _⟩

example : decideNFAEquiv epsilonCycle epsilonOnly = true :=
  (decideNFAEquiv_correct _ _).mpr (epsilonCycle_language.trans epsilonOnly_language.symm)

-- Nondeterminism before a choice versus after it. Both accept {01, 02}.
private def earlyChoice : TraceNFA Nat (Fin 5) where
  start := {0}
  accept := {3,4}
  epsilon := ∅
  labeled := {(0,0,1),(0,0,2),(1,1,3),(2,2,4)}

private def lateChoice : TraceNFA Nat (Fin 3) where
  start := {0}
  accept := {2}
  epsilon := ∅
  labeled := {(0,0,1),(1,1,2),(1,2,2)}

#guard decideNFAEquiv earlyChoice lateChoice

-- Multiple initial and accepting states versus a shared start and final.
private def multi : TraceNFA Nat (Fin 4) where
  start := {0,1}
  accept := {2,3}
  epsilon := ∅
  labeled := {(0,7,2),(1,8,3)}

private def shared : TraceNFA Nat Bool where
  start := {false}
  accept := {true}
  epsilon := ∅
  labeled := {(false,7,true),(false,8,true)}

#guard decideNFAEquiv multi shared

-- Unreachable states contribute labels to the support but no accepted words.
private def unreachable : TraceNFA Nat (Fin 3) where
  start := {0}
  accept := {1,2}
  epsilon := ∅
  labeled := {(0,7,1),(0,8,1),(2,99,2)}

#guard decide (99 ∈ productAlphabet shared unreachable)
#guard decideNFAEquiv shared unreachable
#guard !(unreachable.acceptsSubset [99])

-- A self-loop and a two-state cycle give the same unbounded language.
private def loopNFA : TraceNFA Nat Unit := ⟨⟨∅,{((),0,())}⟩,{()},{()}⟩

private def alternating : TraceNFA Nat Bool :=
  ⟨⟨∅,{(false,0,true),(true,0,false)}⟩,{false},Finset.univ⟩

#guard decideNFAEquiv loopNFA alternating
#guard loopNFA.acceptsSubset (List.replicate 30 0)

private def oneLetter (a : Nat) : TraceNFA Nat Bool :=
  ⟨⟨∅,{(false,a,true)}⟩,{false},{true}⟩

-- A label only in either side's table must be explored.
#guard !(decideNFAEquiv (oneLetter 7) noStates)
#guard !(decideNFAEquiv noStates (oneLetter 7))
#guard !(decideNFAEquiv (oneLetter 7) (oneLetter 8))
#guard decide (productAlphabet (oneLetter 7) (oneLetter 8) = {7,8})

-- The disagreement lies three visible steps away, with a unique accepting word.
private def lengthThree : TraceNFA Nat (Fin 4) :=
  ⟨⟨∅,{(0,0,1),(1,1,2),(2,2,3)}⟩,{0},{3}⟩

#guard !(decideNFAEquiv lengthThree dead)
#guard !(lengthThree.acceptsSubset [])
#guard !(lengthThree.acceptsSubset [0])
#guard !(lengthThree.acceptsSubset [0,1])
#guard lengthThree.acceptsSubset [0,1,2]

-- The start cannot see 17 without taking epsilon, and the 17 edge's
-- destination cannot accept without following two more epsilon edges.
private def silentLetter : TraceNFA Nat (Fin 5) :=
  ⟨⟨{(0,1),(1,0),(2,3),(3,4)},{(1,17,2)}⟩,{0},{4}⟩

#guard decideNFAEquiv silentLetter (oneLetter 17)
#guard !(decideNFAEquiv silentLetter dead)
#guard silentLetter.acceptsSubset [17]

example : decideNFAEquiv silentLetter dead = false := by
  have yes : [17] ∈ silentLetter.language :=
    silentLetter.mem_language.mpr ⟨0,by decide,4,by decide,
      .silent (q := 1) (by decide) (.letter (q := 2) (by decide)
        (.silent (q := 3) (by decide) (.silent (by decide) (.nil _))))⟩
  have no : [17] ∉ dead.language := by
    rw [mem_language]
    rintro ⟨_,_,q,impossible,_⟩
    exact Finset.not_mem_empty q impossible
  cases h : decideNFAEquiv silentLetter dead with
  | false => rfl
  | true =>
    have eq := (decideNFAEquiv_correct _ _).mp h
    exact (no (eq ▸ yes)).elim

-- Missing labels reject even when both automata would accept the empty word.
example : runProduct epsilonCycle epsilonOnly (productStart epsilonCycle epsilonOnly) [42,0] = (∅,∅) := by
  apply runProduct_unsupported
  intro all
  have absent : 42 ∉ productAlphabet epsilonCycle epsilonOnly := by decide
  exact absent (all 42 List.mem_cons_self)

#print axioms StacKATLean.FiniteReachability.reachable
#print axioms StacKATLean.FiniteReachability.mem_reachable
#print axioms epsilonClosure
#print axioms mem_epsilonClosure
#print axioms epsilonClosure_least
#print axioms subsetStep
#print axioms mem_subsetStep
#print axioms acceptsSubset_correct
#print axioms productStep
#print axioms mem_productSuccessors
#print axioms productCapacity_eq_card
#print axioms mem_productReachable
#print axioms runProduct_unsupported
#print axioms decideNFAEquiv
#print axioms decideNFAEquiv_correct

end StacKATLean.PushPop.TraceNFA
