import StacKATLean.PushPop.Filtering

namespace StacKATLean.PushPop

open DyNetKAT.NetKAT KATLean Relation

variable {Symbol : Type} {schema : PacketSchema}

-- A–E. Both phases allow empty blocks, and pushes cannot precede pops.
example (L : Language (TraceOp Symbol)) (h : [] ∈ L) : [] ∈ filterLanguage L :=
  ⟨h, empty_mem_popPushWords⟩

example (ps : List Symbol) : ps.map TraceOp.pop ∈ PopPushWords := pops_mem_popPushWords ps
example (qs : List Symbol) : qs.map TraceOp.push ∈ PopPushWords := pushes_mem_popPushWords qs

example (a b c d : Symbol) : [TraceOp.pop a,.pop b,.push c,.push d] ∈ PopPushWords :=
  mem_popPushWords_iff.mpr ⟨[a,b],[c,d],rfl⟩

example (a b : Symbol) : [TraceOp.push a,.pop b] ∉ PopPushWords :=
  push_pop_not_mem_popPushWords a b

private def pairLanguage (a b : Symbol) : Language (TraceOp Symbol) := {[.push a,.pop b]}

private theorem filter_pair_zero (a b : Symbol) : filterLanguage (pairLanguage a b) = 0 := by
  apply Language.ext
  intro w
  constructor
  · rintro ⟨same,valid⟩
    change w = [.push a,.pop b] at same
    subst w
    exact (push_pop_not_mem_popPushWords a b) valid
  · exact False.elim

-- F. Filtering before closure removes a successful behavior.
example (a : Symbol) :
    filterLanguage (pairLanguage a a) = 0 ∧
    [] ∈ canonicalFilter (pairLanguage a a) ∧
    [] ∉ pushpop (filterLanguage (pairLanguage a a)) := by
  refine ⟨filter_pair_zero a a,
    ⟨⟨[.push a,.pop a],rfl,.single (Cancels.pair [] [] a)⟩,empty_mem_popPushWords⟩,?_⟩
  rw [filter_pair_zero]
  rintro ⟨_,impossible,_⟩
  exact impossible

-- G. A mismatching pair cannot take a cancellation step.
example (a b : Symbol) (different : a ≠ b) :
    (∀ w, ¬ Cancels [TraceOp.push a,.pop b] w) ∧
    filterLanguage (pairLanguage a b) = 0 ∧
    wordSem (schema := schema) [TraceOp.push a,.pop b] = 0 := by
  refine ⟨?_,filter_pair_zero a b,wordSem_mismatch_context [] [] different⟩
  intro w red
  generalize eq : [TraceOp.push a,.pop b] = u at red
  cases red with
  | pair x y v =>
    have lengths := congrArg List.length eq
    simp at lengths
    have empty : x.length = 0 ∧ y.length = 0 := by omega
    obtain rfl := List.length_eq_zero_iff.mp empty.1
    obtain rfl := List.length_eq_zero_iff.mp empty.2
    have ⟨ha,hb⟩ := List.cons.inj (show TraceOp.push a :: [TraceOp.pop b] = .push v :: [.pop v] from eq)
    exact different ((TraceOp.push.inj ha).trans (TraceOp.pop.inj (List.cons.inj hb).1).symm)

-- H. Closure can expose a mismatch that the filter then discards.
example (v a w : Symbol) (_different : v ≠ w) :
    let L : Language (TraceOp Symbol) := {[.push v,.push a,.pop a,.pop w]}
    [TraceOp.push v,.pop w] ∈ pushpop L ∧ [TraceOp.push v,.pop w] ∉ canonicalFilter L :=
  ⟨⟨_,rfl,.single (Cancels.pair [.push v] [.pop w] a)⟩,
    fun mem => push_pop_not_mem_popPushWords v w mem.2⟩

-- I. Nested cancellations leave epsilon in the actual filtered automaton.
example [DecidableEq Symbol] (a b : Symbol) :
    let p : Program Symbol := .seq (.push a) (.seq (.push b) (.seq (.pop b) (.pop a)))
    [] ∈ (canonicalFilterAutomaton (compileNFA p)).language := by
  dsimp only
  rw [compileNFA_canonicalFilter_correct]
  refine ⟨⟨[.push a,.push b,.pop b,.pop a], ?_, ?_⟩,empty_mem_popPushWords⟩
  · simp only [traceLanguage_seq, traceLanguage_push, traceLanguage_pop]
    refine Language.mem_mul.mpr ⟨[.push a],rfl,[.push b,.pop b,.pop a],?_,rfl⟩
    refine Language.mem_mul.mpr ⟨[.push b],rfl,[.pop b,.pop a],?_,rfl⟩
    exact Language.mem_mul.mpr ⟨[.pop b],rfl,[.pop a],rfl,rfl⟩
  · exact (ReflTransGen.single (Cancels.pair [.push a] [.pop a] b)).tail (Cancels.pair [] [] a)

private theorem mem_singleton_star_iff (a : TraceOp Symbol) (w : Word Symbol) :
    w ∈ KStar.kstar ({[a]} : Language (TraceOp Symbol)) ↔ ∃ n, w = List.replicate n a := by
  constructor
  · intro mem
    obtain ⟨words,rfl,each⟩ := Language.mem_kstar.mp mem
    clear mem
    induction words with
    | nil => exact ⟨0,rfl⟩
    | cons first rest ih =>
      have same : first = [a] := each first List.mem_cons_self
      obtain ⟨n,eq⟩ := ih (fun u hu => each u (List.mem_cons_of_mem _ hu))
      exact ⟨n+1, by simp [same,eq,List.replicate_succ]⟩
  · rintro ⟨n,rfl⟩
    induction n with
    | zero => exact Language.nil_mem_kstar _
    | succ n ih =>
      obtain ⟨words,eq,each⟩ := Language.mem_kstar.mp ih
      exact ⟨[a] :: words, by simp [List.replicate_succ,eq],
        List.forall_mem_cons.mpr ⟨rfl,each⟩⟩

private theorem reduces_sublist {u w : Word Symbol} (red : Reduces u w) : List.Sublist w u := by
  induction red with
  | refl => exact List.Sublist.refl _
  | tail _ step ih =>
    cases step with
    | pair x y v =>
      exact (((List.Sublist.refl y).cons (.pop v)).cons (.push v) |>.append_left x).trans ih

-- J. Section 3.2's example, proved for every symbol (in particular 3).
theorem published_filter_example (a : Symbol) :
    canonicalFilter (traceLanguage (.seq (.star (.push a)) (.star (.pop a)))) =
      traceLanguage (.union (.star (.push a)) (.star (.pop a))) := by
  apply Language.ext
  intro w
  simp only [canonicalFilter, mem_filterLanguage, traceLanguage_seq, traceLanguage_union,
    traceLanguage_star, traceLanguage_push, traceLanguage_pop, Language.mem_add, mem_singleton_star_iff]
  constructor
  · rintro ⟨⟨u,mem,red⟩,valid⟩
    obtain ⟨p,hp,q,hq,rfl⟩ := Language.mem_mul.mp mem
    obtain ⟨m,rfl⟩ := (mem_singleton_star_iff _ _).mp hp
    obtain ⟨n,rfl⟩ := (mem_singleton_star_iff _ _).mp hq
    obtain ⟨p,q,rfl,hp,hq⟩ := List.sublist_append_iff.mp (reduces_sublist red)
    obtain ⟨i,_,rfl⟩ := List.sublist_replicate_iff.mp hp
    obtain ⟨j,_,rfl⟩ := List.sublist_replicate_iff.mp hq
    cases i with
    | zero => exact Or.inr ⟨j,rfl⟩
    | succ i =>
      cases j with
      | zero => exact Or.inl ⟨i+1, List.append_nil _⟩
      | succ j =>
        obtain ⟨phase,run⟩ := valid
        rw [scanPhase_append, List.replicate_succ] at run
        change scanPhase (scanPhase (some .afterPush) (List.replicate i (.push a)))
          (List.replicate (j+1) (.pop a)) = some phase at run
        have pushes : scanPhase (some .afterPush) (List.replicate i (.push a)) = some .afterPush := by
          simpa using scanPhase_pushes_after (List.replicate i a)
        rw [pushes, List.replicate_succ] at run
        change scanPhase none (List.replicate j (.pop a)) = some phase at run
        simp at run
  · rintro (⟨n,rfl⟩ | ⟨n,rfl⟩)
    · refine ⟨subset_pushpop _ ?_, ?_⟩
      · exact Language.mem_mul.mpr ⟨_,(mem_singleton_star_iff _ _).mpr ⟨n,rfl⟩,
          [],Language.nil_mem_kstar _,List.append_nil _⟩
      · simpa using pushes_mem_popPushWords (List.replicate n a)
    · refine ⟨subset_pushpop _ ?_, ?_⟩
      · exact Language.mem_mul.mpr ⟨[],Language.nil_mem_kstar _,
          _,(mem_singleton_star_iff _ _).mpr ⟨n,rfl⟩,rfl⟩
      · simpa using pops_mem_popPushWords (List.replicate n a)

example :
    canonicalFilter (traceLanguage (.seq (.star (.push (3 : Nat))) (.star (.pop 3)))) =
      traceLanguage (.union (.star (.push 3)) (.star (.pop 3))) :=
  published_filter_example 3

-- K. Silent transitions at each of the five boundaries.
private def epsMachine : TraceNFA (TraceOp Nat) (Fin 10) where
  start := {0}
  accept := {9}
  epsilon := {(0,1),(2,3),(4,5),(6,7),(8,9)}
  labeled := {(1,.pop 1,2),(3,.pop 2,4),(5,.push 3,6),(7,.push 4,8)}

example : [.pop 1,.pop 2,.push 3,.push 4] ∈ (filterAutomaton epsMachine).language := by
  apply (filterAutomaton_accepts_iff _ _).mpr
  refine ⟨(TraceNFA.mem_language _).mpr ⟨0,by decide,9,by decide,?_⟩,
    mem_popPushWords_iff.mpr ⟨[1,2],[3,4],rfl⟩⟩
  refine .silent (q := 1) (by decide) ?_
  refine .letter (q := 2) (by decide) ?_
  refine .silent (q := 3) (by decide) ?_
  refine .letter (q := 4) (by decide) ?_
  refine .silent (q := 5) (by decide) ?_
  refine .letter (q := 6) (by decide) ?_
  refine .silent (q := 7) (by decide) ?_
  refine .letter (q := 8) (by decide) ?_
  exact .silent (q := 9) (by decide) (.nil _)

-- The product's actual edge table has no pop once it enters the second phase.
#guard !(decide (((1, Phase.afterPush), TraceOp.pop 1, (2, Phase.afterPush)) ∈
  (filterAutomaton epsMachine).labeled))
#guard decide (((6, Phase.afterPush), (7, Phase.afterPush)) ∈ (filterAutomaton epsMachine).epsilon)

-- L. The pop star and the cancelling branch contribute different words.
example (n : Nat) :
    let p : Program Nat := .union (.star (.pop 1)) (.seq (.push 2) (.seq (.pop 2) (.push 3)))
    List.replicate n (.pop 1) ∈ (canonicalFilterAutomaton (compileNFA p)).language ∧
    [.push 3] ∈ (canonicalFilterAutomaton (compileNFA p)).language := by
  dsimp only
  rw [compileNFA_canonicalFilter_correct]
  simp only [traceLanguage_union, traceLanguage_star, traceLanguage_pop,
    traceLanguage_seq, traceLanguage_push]
  refine ⟨⟨subset_pushpop _ (Or.inl ((mem_singleton_star_iff _ _).mpr ⟨n,rfl⟩)), ?_⟩,
    ⟨⟨[.push 2,.pop 2,.push 3], Or.inr ?_, .single (Cancels.pair [] [.push 3] 2)⟩,
      pushes_mem_popPushWords [3]⟩⟩
  · simpa using pops_mem_popPushWords (List.replicate n (1 : Nat))
  · exact Language.mem_mul.mpr ⟨[.push 2],rfl,[.pop 2,.push 3],
      Language.mem_mul.mpr ⟨[.pop 2],rfl,[.push 3],rfl,rfl⟩,rfl⟩

-- M. This accepts empty, unrelated, and arbitrarily long initial stacks.
example [DecidableEq Symbol] (a : Symbol) (packet : schema.Packet) (s : List Symbol) :
    (languageSem (canonicalFilterAutomaton (compileNFA (.seq (.push a) (.pop a)))).language).holds
      (packet,s) (packet,s) := by
  rw [← denote_compileNFA_canonicalFilter, push_pop]
  rfl

#print axioms popPushWords_eq_star
#print axioms popPushWords_regular
#print axioms filterAutomaton
#print axioms filterAutomaton_correct
#print axioms canonicalFilterAutomaton_correct
#print axioms successful_reduces_popPush
#print axioms languageSem_filter_of_pushpop_closed
#print axioms languageSem_filter_pushpop
#print axioms compileNFA_canonicalFilter_correct
#print axioms denote_compileNFA_canonicalFilter
#print axioms published_filter_example

end StacKATLean.PushPop
