import StacKATLean.PushPop.PopPushAutomaton

namespace StacKATLean.PushPop

open Relation

private inductive Value
  | one | two | three
  deriving Fintype, DecidableEq

private abbrev ZLang := Language (ZipLetter Value)
private abbrev TLang := Language (TraceOp Value)
private abbrev VWord := Word Value

-- A. No seed word means no inserted words.
example : poppush (0 : TLang) = 0 := by
  apply Language.ext
  intro w
  exact ⟨fun ⟨_,bad,_⟩ => bad,False.elim⟩

example : (matchingStar : ZLang) * 0 = 0 := mul_zero _

private theorem zip_one : zipLanguage (1 : TLang) = 1 := by
  apply Language.ext
  intro w
  rw [Language.mem_one]
  constructor
  · rintro ⟨u,mem,eq⟩
    obtain rfl := (Language.mem_one u).mp mem
    exact (Option.some.inj eq).symm
  · rintro rfl
    exact ⟨[],Language.nil_mem_one,rfl⟩

-- B and D. The epsilon seed allows any finite sequence of matching insertions.
example : zipLanguage (poppush (1 : TLang)) = matchingStar := by
  rw [lemma_3_4, zip_one, mul_one]

example (vs : List Value) : vs.map matchingLetter ∈ zipLanguage (poppush (1 : TLang)) := by
  rw [lemma_3_4, zip_one, mul_one]
  exact mem_matchingStar_iff.mpr ⟨vs,rfl⟩

example : ([matchingLetter Value.one,matchingLetter Value.three,matchingLetter Value.two] : ZipWord Value) ∈
    zipLanguage (poppush (1 : TLang)) := by
  rw [lemma_3_4, zip_one, mul_one]
  exact mem_matchingStar_iff.mpr ⟨[.one,.three,.two],rfl⟩

example : ([] : ZipWord Value) ∈ zipLanguage (poppush (1 : TLang)) := by
  rw [lemma_3_4, zip_one, mul_one]
  exact nil_mem_matchingStar

example (v : Value) : [matchingLetter v] ∈ zipLanguage (poppush (1 : TLang)) := by
  rw [lemma_3_4, zip_one, mul_one]
  exact mem_matchingStar_iff.mpr ⟨[v],rfl⟩

-- C. An insertion appears before the old boundary letter.
example (a b v : Value) :
    let w : VWord := [.pop a,.pop v,.push v,.push b]
    w ∈ poppush ({[.pop a,.push b]} : TLang) ∧ zipWord w = some [.paired v v,.paired a b] :=
  ⟨⟨[.pop a,.push b],rfl,.single (Inserts.middle [a] [b] v)⟩,rfl⟩

-- E and F. A previously exhausted side receives the new matching letter.
example (a b v : Value) :
    let w : VWord := [.pop a,.pop b,.pop v,.push v]
    w ∈ poppush ({[.pop a,.pop b]} : TLang) ∧ zipWord w = some [.paired v v,.popOnly b,.popOnly a] :=
  ⟨⟨_,rfl,.single (Inserts.middle [a,b] [] v)⟩,rfl⟩

example (a b v : Value) :
    let w : VWord := [.pop v,.push v,.push a,.push b]
    w ∈ poppush ({[.push a,.push b]} : TLang) ∧ zipWord w = some [.paired v v,.pushOnly a,.pushOnly b] :=
  ⟨⟨_,rfl,.single (Inserts.middle [] [a,b] v)⟩,rfl⟩

private theorem invalid_singleton (w : VWord) (noZip : zipWord w = none) :
    poppush ({w} : TLang) = {w} ∧ zipLanguage (poppush ({w} : TLang)) = 0 := by
  have invariant : poppush ({w} : TLang) = {w} := by
    apply le_antisymm _ (subset_poppush _)
    rintro u ⟨base,mem,steps⟩
    change base = w at mem
    subst base
    rcases steps.cases_head with eq | ⟨_,first,_⟩
    · exact eq.symm
    · exact (zipWord_none_iff.mp noZip first.source_valid).elim
  refine ⟨invariant,?_⟩
  rw [invariant]
  apply Language.ext
  intro z
  constructor
  · rintro ⟨base,mem,zip⟩
    change base = w at mem
    subst base
    rw [noZip] at zip
    contradiction
  · exact False.elim

-- G. Invalid words survive as original words but have no insertions or zip.
example (a b : Value) :
    poppush ({[.push a,.pop b]} : TLang) = {[.push a,.pop b]} ∧
    zipLanguage (poppush ({[.push a,.pop b]} : TLang)) = 0 :=
  invalid_singleton _ rfl

example (a b c : Value) :
    poppush ({[.pop a,.push b,.pop c]} : TLang) = {[.pop a,.push b,.pop c]} ∧
    zipLanguage (poppush ({[.pop a,.push b,.pop c]} : TLang)) = 0 :=
  invalid_singleton _ rfl

-- H. Only the valid seed word contributes to the zipped language.
example (a b : Value) :
    zipLanguage (poppush (({[.push a,.pop b]} : TLang) + {[.pop a,.push b]})) =
      matchingStar * ({[.paired a b]} : ZLang) := by
  rw [lemma_3_4]
  congr 1
  apply Language.ext
  intro z
  constructor
  · rintro ⟨w,h | h,eq⟩
    · change w = [.push a,.pop b] at h
      subst w
      contradiction
    · change w = [.pop a,.push b] at h
      subst w
      exact (Option.some.inj eq).symm
  · intro eq
    change z = [.paired a b] at eq
    subst z
    exact ⟨[.pop a,.push b],Or.inr rfl,rfl⟩

-- I, J and L. Full finite domain, mismatch, empty domain, and unbounded repetition.
example (v : Value) : [matchingLetter v] ∈ (matchingStarNFA (Symbol := Value)).language := by
  rw [matchingStarNFA_correct]
  exact mem_matchingStar_iff.mpr ⟨[v],rfl⟩

#guard decide ((((), .paired .three .three, ()) : Unit × ZipLetter Value × Unit) ∈
  (matchingStarNFA (Symbol := Value)).labeled)

example (a b : Value) (different : a ≠ b) :
    [ZipLetter.paired a b] ∉ (matchingStarNFA (Symbol := Value)).language := by
  rw [matchingStarNFA_accepts_iff]
  intro all
  obtain ⟨v,eq⟩ := all _ List.mem_cons_self
  have ⟨ha,hb⟩ := ZipLetter.paired.inj eq
  exact different (ha.trans hb.symm)

example : (matchingStarNFA (Symbol := Empty)).language = 1 := by
  rw [matchingStarNFA_correct]
  apply Language.ext
  intro w
  rw [mem_matchingStar_iff, Language.mem_one]
  constructor
  · rintro ⟨vs,eq⟩
    cases vs with
    | nil => exact eq
    | cons v _ => exact nomatch v
  · rintro rfl
    exact ⟨[],rfl⟩

example (vs : List Value) :
    vs.map matchingLetter ∈ (matchingStarNFA (Symbol := Value)).language := by
  rw [matchingStarNFA_correct]
  exact mem_matchingStar_iff.mpr ⟨vs,rfl⟩

-- M. Prefix loops cannot make an empty source language accept.
private def noExit : TraceNFA (ZipLetter Value) Unit := ⟨⟨∅,∅⟩,{()},∅⟩

example : (prependMatchingStar noExit).language = 0 := by
  rw [prependMatchingStar_correct]
  have noLanguage : noExit.language = 0 := by
    apply Language.ext
    intro w
    rw [TraceNFA.mem_language]
    exact ⟨fun ⟨_,_,_,bad,_⟩ => Finset.not_mem_empty _ bad,False.elim⟩
  rw [noLanguage, mul_zero]

-- A prefix over the whole domain followed by a source epsilon edge.
private def silentSource : TraceNFA (ZipLetter Value) Bool :=
  ⟨⟨{(false,true)},∅⟩,{false},{true}⟩

example : [matchingLetter Value.three] ∈ (prependMatchingStar silentSource).language := by
  rw [prependMatchingStar_correct]
  refine Language.mem_mul.mpr ⟨_,mem_matchingStar_iff.mpr ⟨[.three],rfl⟩,[],?_,rfl⟩
  exact silentSource.mem_language.mpr ⟨false,by decide,true,by decide,TraceGraph.skip (by decide)⟩

-- N. A value absent from the source program can still be inserted.
private def sample : Program Value := .seq (.pop .one) (.push .two)

example : [.paired .three .three,.paired .one .two] ∈
    (poppushCanonicalAutomaton (compileNFA sample)).language := by
  rw [lemma_3_6]
  refine insert_matching_prefix _ [Value.three] (z := [.paired .one .two]) ?_
  refine ⟨[.pop .one,.push .two],⟨subset_pushpop _ ?_,?_⟩,rfl⟩
  · simp only [sample, traceLanguage_seq, traceLanguage_pop, traceLanguage_push]
    exact Language.mem_mul.mpr ⟨[.pop .one],rfl,[.push .two],rfl,rfl⟩
  · exact mem_popPushWords_iff.mpr ⟨[.one],[.two],rfl⟩

-- K. Write the three source languages explicitly to isolate the published
-- example's language argument from the general compiler correctness proof.
private def push3 : Program Value := .star (.push .three)
private def pop3 : Program Value := .star (.pop .three)
private def pushFirst := Program.seq push3 pop3
private def choice := Program.union push3 pop3
private def popFirst := Program.seq pop3 push3

private theorem singletonStar {α : Type} (a : α) (w : List α) :
    w ∈ KStar.kstar ({[a]} : Language α) ↔ ∃ n, w = List.replicate n a := by
  constructor
  · intro mem
    obtain ⟨words,rfl,each⟩ := Language.mem_kstar.mp mem
    clear mem
    induction words with
    | nil => exact ⟨0,rfl⟩
    | cons word rest ih =>
      have same : word = [a] := each word List.mem_cons_self
      obtain ⟨n,eq⟩ := ih (fun u hu => each u (List.mem_cons_of_mem _ hu))
      exact ⟨n+1,by simp [same,eq,List.replicate_succ]⟩
  · rintro ⟨n,rfl⟩
    induction n with
    | zero => exact Language.nil_mem_kstar _
    | succ n ih =>
      obtain ⟨words,eq,each⟩ := Language.mem_kstar.mp ih
      exact ⟨[a] :: words,by simp [List.replicate_succ,eq],
        List.forall_mem_cons.mpr ⟨rfl,each⟩⟩

private theorem pop_mem (w : VWord) :
    w ∈ traceLanguage pop3 ↔ ∃ n, w = List.replicate n (.pop .three) :=
  singletonStar _ w

private theorem push_mem (w : VWord) :
    w ∈ traceLanguage push3 ↔ ∃ n, w = List.replicate n (.push .three) :=
  singletonStar _ w

private theorem pops_valid (w : VWord) (h : w ∈ traceLanguage pop3) : w ∈ PopPushWords := by
  obtain ⟨n,rfl⟩ := (pop_mem w).mp h
  simpa using pops_mem_popPushWords (List.replicate n Value.three)

private theorem pushes_valid (w : VWord) (h : w ∈ traceLanguage push3) : w ∈ PopPushWords := by
  obtain ⟨n,rfl⟩ := (push_mem w).mp h
  simpa using pushes_mem_popPushWords (List.replicate n Value.three)

private theorem choice_valid : traceLanguage choice ≤ PopPushWords := by
  intro w h
  rcases h with push | pop
  · exact pushes_valid w push
  · exact pops_valid w pop

private theorem popFirst_valid : traceLanguage popFirst ≤ PopPushWords := by
  intro w h
  obtain ⟨p,hp,q,hq,rfl⟩ := Language.mem_mul.mp h
  obtain ⟨m,rfl⟩ := (pop_mem p).mp hp
  obtain ⟨n,rfl⟩ := (push_mem q).mp hq
  apply mem_popPushWords_iff.mpr
  exact ⟨List.replicate m .three,List.replicate n .three,by simp⟩

private theorem no_cancel_of_valid {u w : VWord} (valid : u ∈ PopPushWords)
    (step : Cancels u w) : False := by
  cases step with
  | pair x y v =>
    obtain ⟨phase,h⟩ := valid
    rw [scanPhase_append] at h
    cases eq : scanPhase (some .beforePush) x with
    | none => simp [eq] at h
    | some s =>
      rw [eq] at h
      cases s <;> (change scanPhase none y = some phase at h; simp at h)

private theorem canonical_of_filtered {L : TLang} (valid : L ≤ PopPushWords) :
    canonicalFilter L = L := by
  have closed : pushpop L = L := by
    apply le_antisymm _ (subset_pushpop L)
    rintro w ⟨u,mem,red⟩
    rcases red.cases_head with eq | ⟨_,step,_⟩
    · exact eq ▸ mem
    · exact (no_cancel_of_valid (valid mem) step).elim
  rw [canonicalFilter, closed]
  exact le_antisymm (filterLanguage_subset _) (fun _ h => ⟨h,valid h⟩)

private theorem reduces_sublist {u w : VWord} (red : Reduces u w) : List.Sublist w u := by
  induction red with
  | refl => exact List.Sublist.refl _
  | tail _ step ih =>
    cases step with
    | pair x y v => exact (((List.Sublist.refl y).cons (.pop v)).cons (.push v) |>.append_left x).trans ih

private theorem pushFirst_filter : canonicalFilter (traceLanguage pushFirst) = traceLanguage choice := by
  apply Language.ext
  intro w
  constructor
  · rintro ⟨⟨u,mem,red⟩,valid⟩
    obtain ⟨p,hp,q,hq,rfl⟩ := Language.mem_mul.mp mem
    obtain ⟨m,rfl⟩ := (push_mem p).mp hp
    obtain ⟨n,rfl⟩ := (pop_mem q).mp hq
    have sub : List.Sublist w (List.replicate m (.push Value.three) ++ List.replicate n (.pop Value.three)) :=
      reduces_sublist red
    obtain ⟨ps,qs,rfl,hp,hq⟩ := List.sublist_append_iff.mp sub
    obtain ⟨i,_,rfl⟩ := List.sublist_replicate_iff.mp hp
    obtain ⟨j,_,rfl⟩ := List.sublist_replicate_iff.mp hq
    cases i with
    | zero => exact Or.inr ((pop_mem _).mpr ⟨j,rfl⟩)
    | succ i =>
      cases j with
      | zero => exact Or.inl ((push_mem _).mpr ⟨i+1,List.append_nil _⟩)
      | succ j =>
        obtain ⟨phase,h⟩ := valid
        rw [scanPhase_append, List.replicate_succ] at h
        change scanPhase (scanPhase (some .afterPush) (List.replicate i (.push Value.three)))
          (List.replicate (j+1) (.pop Value.three)) = some phase at h
        have pushes : scanPhase (some .afterPush) (List.replicate i (.push Value.three)) = some .afterPush := by
          simpa using scanPhase_pushes_after (List.replicate i Value.three)
        rw [pushes, List.replicate_succ] at h
        change scanPhase none (List.replicate j (.pop Value.three)) = some phase at h
        simp at h
  · intro mem
    refine ⟨subset_pushpop _ ?_,choice_valid mem⟩
    rcases mem with push | pop
    · exact Language.mem_mul.mpr ⟨w,push,[],Language.nil_mem_kstar _,List.append_nil _⟩
    · exact Language.mem_mul.mpr ⟨[],Language.nil_mem_kstar _,w,pop,rfl⟩

private theorem choice_le_popFirst : traceLanguage choice ≤ traceLanguage popFirst := by
  intro w mem
  rcases mem with push | pop
  · exact Language.mem_mul.mpr ⟨[],Language.nil_mem_kstar _,w,push,rfl⟩
  · exact Language.mem_mul.mpr ⟨w,pop,[],Language.nil_mem_kstar _,List.append_nil _⟩

private theorem zip_mono {L M : TLang} (sub : L ≤ M) : zipLanguage L ≤ zipLanguage M := by
  rintro z ⟨w,mem,eq⟩
  exact ⟨w,sub mem,eq⟩

private theorem zipped_replicates (m n : Nat) :
    zipHalves (List.replicate m Value.three) (List.replicate n Value.three) ∈
      matchingStar * zipLanguage (traceLanguage choice) := by
  induction m generalizing n with
  | zero =>
    refine Language.mem_mul.mpr ⟨[],nil_mem_matchingStar,_,?_,rfl⟩
    exact ⟨List.replicate n (.push .three),Or.inl ((push_mem _).mpr ⟨n,rfl⟩),by
      simpa using zipWord_only_pushes (List.replicate n Value.three)⟩
  | succ m ih =>
    cases n with
    | zero =>
      refine Language.mem_mul.mpr ⟨[],nil_mem_matchingStar,_,?_,rfl⟩
      exact ⟨List.replicate (m+1) (.pop .three),Or.inr ((pop_mem _).mpr ⟨m+1,rfl⟩),by
        simpa using zipWord_only_pops (List.replicate (m+1) Value.three)⟩
    | succ n =>
      obtain ⟨u,hu,v,hv,eq⟩ := Language.mem_mul.mp (ih n)
      have single : [matchingLetter Value.three] ∈ matchingStar :=
        mem_matchingStar_iff.mpr ⟨[.three],rfl⟩
      exact Language.mem_mul.mpr ⟨matchingLetter .three :: u,
        matchingStar_append single hu,v,hv,congrArg (matchingLetter Value.three :: ·) eq⟩

private theorem zipped_popFirst_sub :
    zipLanguage (traceLanguage popFirst) ≤ matchingStar * zipLanguage (traceLanguage choice) := by
  rintro z ⟨w,mem,zip⟩
  obtain ⟨p,hp,q,hq,rfl⟩ := Language.mem_mul.mp mem
  obtain ⟨m,rfl⟩ := (pop_mem p).mp hp
  obtain ⟨n,rfl⟩ := (push_mem q).mp hq
  have eq := zipWord_blocks (List.replicate m Value.three) (List.replicate n Value.three)
  simp only [List.map_replicate, List.reverse_replicate] at eq
  rw [eq] at zip
  obtain rfl := Option.some.inj zip
  exact zipped_replicates m n

private theorem prefixed_popFirst :
    matchingStar * zipLanguage (traceLanguage popFirst) =
      matchingStar * zipLanguage (traceLanguage choice) := by
  apply le_antisymm _ (Language.le_mul_congr le_rfl (zip_mono choice_le_popFirst))
  calc
    _ ≤ matchingStar * (matchingStar * zipLanguage (traceLanguage choice)) :=
      Language.le_mul_congr le_rfl zipped_popFirst_sub
    _ = _ := by
      rw [← mul_assoc, show (matchingStar : ZLang) * matchingStar = matchingStar from kstar_mul_kstar _]

private theorem final_language (p : Program Value) :
    (poppushCanonicalAutomaton (compileNFA p)).language =
      matchingStar * zipLanguage (canonicalFilter (traceLanguage p)) := by
  rw [poppushCanonicalAutomaton_prefix, compileNFA_correct, canonicalFilter]

theorem published_canonical_languages :
    (poppushCanonicalAutomaton (compileNFA pushFirst)).language =
      (poppushCanonicalAutomaton (compileNFA choice)).language ∧
    (poppushCanonicalAutomaton (compileNFA popFirst)).language =
      (poppushCanonicalAutomaton (compileNFA choice)).language := by
  simp only [final_language, pushFirst_filter, canonical_of_filtered choice_valid,
    canonical_of_filtered popFirst_valid]
  exact ⟨True.intro,prefixed_popFirst⟩

example :
    [.paired .three .three] ∈ (poppushCanonicalAutomaton (compileNFA pushFirst)).language ∧
    [.paired .three .three] ∈ (poppushCanonicalAutomaton (compileNFA choice)).language ∧
    [.paired .three .three] ∈ (poppushCanonicalAutomaton (compileNFA popFirst)).language := by
  have h : [matchingLetter Value.three] ∈ (poppushCanonicalAutomaton (compileNFA choice)).language := by
    rw [final_language, canonical_of_filtered choice_valid]
    exact Language.mem_mul.mpr ⟨_, mem_matchingStar_iff.mpr ⟨[.three],rfl⟩,
      [], ⟨[],Or.inl (Language.nil_mem_kstar _),rfl⟩,List.append_nil _⟩
  rw [published_canonical_languages.1, published_canonical_languages.2]
  exact ⟨h,h,h⟩

#print axioms mem_poppush
#print axioms poppush_idem
#print axioms poppush_subset_popPushWords
#print axioms languageSem_poppush
#print axioms mem_matchingStar_iff_all
#print axioms lemma_3_4
#print axioms matchingStarNFA
#print axioms matchingStarNFA_correct
#print axioms prependMatchingStar
#print axioms prependMatchingStar_correct
#print axioms poppushCanonicalAutomaton_prefix
#print axioms poppushCanonicalAutomaton_correct
#print axioms lemma_3_6
#print axioms published_canonical_languages

end StacKATLean.PushPop
