import StacKATLean.PushPop.Zipping

namespace StacKATLean.PushPop

open Relation

-- A–G. Boundary order, padding, and rejection.
example : zipWord ([] : Word Nat) = some [] := rfl
example : zipWord ([.pop 1,.pop 2,.pop 3] : Word Nat) =
    some [.popOnly 3,.popOnly 2,.popOnly 1] := rfl
example : zipWord ([.push 1,.push 2,.push 3] : Word Nat) =
    some [.pushOnly 1,.pushOnly 2,.pushOnly 3] := rfl
example : zipWord ([.pop 1,.pop 2,.push 3,.push 4] : Word Nat) =
    some [.paired 2 3,.paired 1 4] := rfl
example : zipWord ([.pop 1,.push 2,.push 3] : Word Nat) =
    some [.paired 1 2,.pushOnly 3] := rfl
example : zipWord ([.pop 1,.pop 2,.pop 3,.push 4] : Word Nat) =
    some [.paired 3 4,.popOnly 2,.popOnly 1] := rfl
example : zipWord ([.push 1,.pop 2] : Word Nat) = none := rfl
example : zipWord ([.pop 1,.push 2,.pop 3] : Word Nat) = none := rfl

-- H–J. Round-tripping, automatic filtering, and distinct filtered languages.
example {Symbol : Type} {u v : Word Symbol} {z : ZipWord Symbol}
    (hu : zipWord u = some z) (hv : zipWord v = some z) : u = v :=
  zipWord_injective hu hv

example (L : Language (TraceOp Nat)) : zipLanguage (filterLanguage L) = zipLanguage L :=
  lemma_3_2 L

example : zipLanguage ({[.pop 1,.push 1]} : Language (TraceOp Nat)) ≠
    zipLanguage ({[]} : Language (TraceOp Nat)) := by
  intro eq
  have sub₁ : ({[.pop 1,.push 1]} : Language (TraceOp Nat)) ≤ PopPushWords := by
    intro w h
    change w = [.pop 1,.push 1] at h
    subst w
    exact mem_popPushWords_iff.mpr ⟨[1],[1],rfl⟩
  have sub₂ : ({[]} : Language (TraceOp Nat)) ≤ PopPushWords := by
    intro w h
    change w = [] at h
    subst w
    exact empty_mem_popPushWords
  have same := (lemma_3_3 _ _ sub₁ sub₂).mp eq
  have mem : [TraceOp.pop 1, .push 1] ∈ ({[]} : Language (TraceOp Nat)) :=
    same ▸ (show [TraceOp.pop 1,.push 1] ∈ ({[.pop 1,.push 1]} : Language (TraceOp Nat)) from rfl)
  contradiction

-- K. Source epsilon steps on both sides and at every word boundary.
private def epsMachine : TraceNFA (TraceOp Nat) (Fin 10) where
  start := {0}
  accept := {9}
  epsilon := {(0,1),(2,3),(4,5),(6,7),(8,9)}
  labeled := {(1,.pop 1,2),(3,.pop 2,4),(5,.push 3,6),(7,.push 4,8)}

example : [.paired 2 3,.paired 1 4] ∈ (zipAutomaton epsMachine).language := by
  rw [zipAutomaton_correct]
  refine ⟨[.pop 1,.pop 2,.push 3,.push 4], (TraceNFA.mem_language _).mpr ⟨0,by decide,9,by decide,?_⟩,rfl⟩
  refine .silent (q := 1) (by decide) ?_
  refine .letter (q := 2) (by decide) ?_
  refine .silent (q := 3) (by decide) ?_
  refine .letter (q := 4) (by decide) ?_
  refine .silent (q := 5) (by decide) ?_
  refine .letter (q := 6) (by decide) ?_
  refine .silent (q := 7) (by decide) ?_
  refine .letter (q := 8) (by decide) ?_
  exact .silent (q := 9) (by decide) (.nil _)

-- Check the finite tables themselves, including both done spectators.
#guard decide (((some 4,some 4) : ZipState (Fin 10)) ∈ (zipAutomaton epsMachine).start)
#guard decide ((((some 1,none),(some 0,none)) : ZipState (Fin 10) × ZipState (Fin 10)) ∈
  (zipAutomaton epsMachine).epsilon)
#guard decide ((((none,some 8),(none,some 9)) : ZipState (Fin 10) × ZipState (Fin 10)) ∈
  (zipAutomaton epsMachine).epsilon)
#guard decide ((((some 0,none),(none,none)) : ZipState (Fin 10) × ZipState (Fin 10)) ∈
  (zipAutomaton epsMachine).epsilon)
#guard decide ((((none,some 9),(none,none)) : ZipState (Fin 10) × ZipState (Fin 10)) ∈
  (zipAutomaton epsMachine).epsilon)
#guard decide ((((some 4,some 5), ZipLetter.paired 2 3, (some 3,some 6)) :
  ZipState (Fin 10) × ZipLetter Nat × ZipState (Fin 10)) ∈ (zipAutomaton epsMachine).labeled)

-- L. The two paths through a compiled union give exactly two zipped words.
example : (zipAutomaton (compileNFA (.union (.pop (1 : Nat)) (.push 2)))).language =
    ({[.popOnly 1]} : Language (ZipLetter Nat)) + {[.pushOnly 2]} := by
  rw [zipAutomaton_correct, compileNFA_correct, traceLanguage_union, traceLanguage_pop, traceLanguage_push]
  apply Language.ext
  intro z
  constructor
  · rintro ⟨w, h | h, eq⟩
    · change w = [.pop 1] at h
      subst w
      exact Or.inl (Option.some.inj eq.symm)
    · change w = [.push 2] at h
      subst w
      exact Or.inr (Option.some.inj eq.symm)
  · rintro (h | h)
    · change z = [.popOnly 1] at h
      exact ⟨[.pop 1],Or.inl rfl,congrArg some h.symm⟩
    · change z = [.pushOnly 2] at h
      exact ⟨[.push 2],Or.inr rfl,congrArg some h.symm⟩

-- M. Empty language and singleton epsilon.
example : (zipAutomaton (compileNFA (.zero : Program Nat))).language = 0 := by
  rw [zipAutomaton_correct, compileNFA_correct, traceLanguage_zero]
  apply Language.ext
  intro z
  exact ⟨fun ⟨_,bad,_⟩ => bad, False.elim⟩

example : (zipAutomaton (compileNFA (.one : Program Nat))).language = 1 := by
  rw [zipAutomaton_correct, compileNFA_correct, traceLanguage_one]
  apply Language.ext
  intro z
  rw [Language.mem_one]
  constructor
  · rintro ⟨w,h,eq⟩
    obtain rfl := (Language.mem_one w).mp h
    exact (Option.some.inj eq).symm
  · rintro rfl
    exact ⟨[],Language.nil_mem_one,rfl⟩

private theorem replicate_mem_star {α : Type} (a : α) (n : Nat) :
    List.replicate n a ∈ KStar.kstar ({[a]} : Language α) := by
  induction n with
  | zero => exact Language.nil_mem_kstar _
  | succ n ih =>
    obtain ⟨words,eq,each⟩ := Language.mem_kstar.mp ih
    exact ⟨[a] :: words, by simp [List.replicate_succ,eq],
      List.forall_mem_cons.mpr ⟨rfl,each⟩⟩

-- N. The source automaton's star loop supports every finite number of iterations.
example (n : Nat) : List.replicate n (.popOnly 1) ∈
    (zipAutomaton (compileNFA (.star (.pop (1 : Nat))))).language := by
  rw [zipAutomaton_correct, compileNFA_correct, traceLanguage_star, traceLanguage_pop]
  refine ⟨List.replicate n (.pop 1),replicate_mem_star _ _,?_⟩
  simpa using zipWord_only_pops (List.replicate n (1 : Nat))

private def pushesThenPops : Program Nat := .seq (.star (.push 3)) (.star (.pop 3))
private def popsThenPushes : Program Nat := .seq (.star (.pop 3)) (.star (.push 3))

private theorem reduces_sublist {u w : Word Nat} (red : Reduces u w) : List.Sublist w u := by
  induction red with
  | refl => exact List.Sublist.refl _
  | tail _ step ih =>
    cases step with
    | pair x y v =>
      exact (((List.Sublist.refl y).cons (.pop v)).cons (.push v) |>.append_left x).trans ih

private theorem mem_star_singleton {α : Type} {a : α} {w : List α}
    (h : w ∈ KStar.kstar ({[a]} : Language α)) : ∃ n, w = List.replicate n a := by
  obtain ⟨words,rfl,each⟩ := Language.mem_kstar.mp h
  clear h
  induction words with
  | nil => exact ⟨0,rfl⟩
  | cons first rest ih =>
    have same : first = [a] := each first List.mem_cons_self
    obtain ⟨n,eq⟩ := ih (fun u hu => each u (List.mem_cons_of_mem _ hu))
    exact ⟨n+1, by simp [same,eq,List.replicate_succ]⟩

-- O. Reversing the order of the two star blocks changes the zipped language.
example :
    [.paired 3 3] ∈ (zippedCanonicalAutomaton (compileNFA popsThenPushes)).language ∧
    [.paired 3 3] ∉ (zippedCanonicalAutomaton (compileNFA pushesThenPops)).language := by
  rw [compileNFA_zippedCanonical_correct, compileNFA_zippedCanonical_correct]
  refine ⟨⟨[.pop 3,.push 3],subset_pushpop _ ?_,rfl⟩,?_⟩
  · simp only [popsThenPushes, traceLanguage_seq, traceLanguage_star, traceLanguage_push, traceLanguage_pop]
    exact Language.mem_mul.mpr ⟨[.pop 3],replicate_mem_star _ 1,[.push 3],replicate_mem_star _ 1,rfl⟩
  · rintro ⟨w,⟨u,mem,red⟩,eq⟩
    have same : w = [.pop 3,.push 3] := zipWord_injective eq rfl
    subst w
    simp only [pushesThenPops, traceLanguage_seq, traceLanguage_star, traceLanguage_push, traceLanguage_pop] at mem
    obtain ⟨ps,hp,qs,hq,rfl⟩ := Language.mem_mul.mp mem
    obtain ⟨m,rfl⟩ := mem_star_singleton hp
    obtain ⟨n,rfl⟩ := mem_star_singleton hq
    have sub : List.Sublist ([.pop 3,.push 3] : Word Nat)
        (List.replicate m (.push 3) ++ List.replicate n (.pop 3)) := reduces_sublist red
    obtain ⟨xs,ys,shape,hx,hy⟩ := List.sublist_append_iff.mp sub
    obtain ⟨i,_,rfl⟩ := List.sublist_replicate_iff.mp hx
    obtain ⟨j,_,rfl⟩ := List.sublist_replicate_iff.mp hy
    cases i with
    | succ i => simp [List.replicate_succ] at shape
    | zero =>
      have bad : TraceOp.push 3 ∈ List.replicate j (.pop (3 : Nat)) := by
        rw [← show ([.pop 3,.push 3] : Word Nat) = List.replicate j (.pop 3) from shape]
        simp
      simp at bad

-- P. Compile, cancel, filter, and zip a program that leaves a single push.
private def exampleProgram : Program Nat := .seq (.push 0) (.seq (.pop 0) (.push 1))

example : [.pushOnly 1] ∈ (zippedCanonicalAutomaton (compileNFA exampleProgram)).language := by
  rw [zippedCanonicalAutomaton_correct, compileNFA_correct]
  refine ⟨[.push 1],⟨⟨[.push 0,.pop 0,.push 1],?_,.single (Cancels.pair [] [.push 1] 0)⟩,
    pushes_mem_popPushWords [1]⟩,rfl⟩
  simp only [exampleProgram, traceLanguage_seq, traceLanguage_push, traceLanguage_pop]
  exact Language.mem_mul.mpr ⟨[.push 0],rfl,[.pop 0,.push 1],
    Language.mem_mul.mpr ⟨[.pop 0],rfl,[.push 1],rfl,rfl⟩,rfl⟩

example : (zippedCanonicalAutomaton (compileNFA exampleProgram)).language =
    zipLanguage (pushpop (traceLanguage exampleProgram)) :=
  compileNFA_zippedCanonical_correct _

#print axioms zipWord_eq_some_iff
#print axioms zipWord_length
#print axioms zipWord_none_iff
#print axioms zipWord_injective
#print axioms unzip_zipWord
#print axioms lemma_3_2
#print axioms lemma_3_3
#print axioms zipAutomaton
#print axioms ZipAutomaton.mem_epsilon
#print axioms ZipAutomaton.mem_labeled
#print axioms lemma_3_5
#print axioms zippedCanonicalAutomaton_correct
#print axioms compileNFA_zippedCanonical_correct

end StacKATLean.PushPop
