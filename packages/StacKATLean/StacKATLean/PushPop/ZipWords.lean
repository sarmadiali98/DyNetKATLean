import StacKATLean.PushPop.Filtering

namespace StacKATLean.PushPop

variable {Symbol : Type}

/-- The left component is a pop, read backwards from the boundary.
The right component is a push, read forwards. A one-sided letter means
the other side is done. Both sides done is a state, so has no letter. -/
inductive ZipLetter (Symbol : Type)
  | paired (pop push : Symbol)
  | popOnly (pop : Symbol)
  | pushOnly (push : Symbol)
  deriving DecidableEq, Fintype

abbrev ZipWord (Symbol : Type) := List (ZipLetter Symbol)

def ZipLetter.popValue : ZipLetter Symbol → Option Symbol
  | .paired a _ | .popOnly a => some a
  | .pushOnly _ => none

def ZipLetter.pushValue : ZipLetter Symbol → Option Symbol
  | .paired _ b | .pushOnly b => some b
  | .popOnly _ => none

theorem ZipLetter.has_value (letter : ZipLetter Symbol) :
    letter.popValue.isSome || letter.pushValue.isSome := by
  cases letter <;> rfl

/-- Both lists are in traversal order: reverse pop order and forward push order. -/
def zipHalves : List Symbol → List Symbol → ZipWord Symbol
  | [], bs => bs.map .pushOnly
  | a :: as, [] => (a :: as).map .popOnly
  | a :: as, b :: bs => .paired a b :: zipHalves as bs

@[simp] theorem zipHalves_nil_left (bs : List Symbol) : zipHalves [] bs = bs.map .pushOnly := rfl

@[simp] theorem zipHalves_nil_right (as : List Symbol) : zipHalves as [] = as.map .popOnly := by
  cases as <;> rfl

@[simp] theorem zipHalves_pair (a b : Symbol) (as bs : List Symbol) :
    zipHalves (a :: as) (b :: bs) = .paired a b :: zipHalves as bs := rfl

theorem zipHalves_append_of_length_eq (as bs cs ds : List Symbol) (same : as.length = bs.length) :
    zipHalves (as ++ cs) (bs ++ ds) = List.zipWith ZipLetter.paired as bs ++ zipHalves cs ds := by
  induction as generalizing bs with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp same.symm
    rfl
  | cons a as ih =>
    cases bs with
    | nil => simp at same
    | cons b bs =>
      have lengths : as.length = bs.length := Nat.succ.inj same
      exact congrArg (ZipLetter.paired a b :: ·) (ih bs lengths)

theorem zipHalves_equal_length (as bs : List Symbol) (same : as.length = bs.length) :
    zipHalves as bs = List.zipWith ZipLetter.paired as bs := by
  simpa using zipHalves_append_of_length_eq as bs [] [] same

theorem zipHalves_extra_pops (as bs rest : List Symbol) (same : as.length = bs.length) :
    zipHalves (as ++ rest) bs = List.zipWith ZipLetter.paired as bs ++ rest.map .popOnly := by
  simpa using zipHalves_append_of_length_eq as bs rest [] same

theorem zipHalves_extra_pushes (as bs rest : List Symbol) (same : as.length = bs.length) :
    zipHalves as (bs ++ rest) = List.zipWith ZipLetter.paired as bs ++ rest.map .pushOnly := by
  simpa using zipHalves_append_of_length_eq as bs [] rest same

theorem zipHalves_length (as bs : List Symbol) :
    (zipHalves as bs).length = max as.length bs.length := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs => simp [ih, Nat.succ_max_succ]

@[simp] theorem zipHalves_popValues (as bs : List Symbol) :
    (zipHalves as bs).filterMap ZipLetter.popValue = as := by
  induction as generalizing bs with
  | nil => simp [List.filterMap_map, Function.comp_def, ZipLetter.popValue]
  | cons a as ih =>
    cases bs with
    | nil => simp [List.filterMap_map, Function.comp_def, ZipLetter.popValue]
    | cons b bs => simp [ZipLetter.popValue, ih]

@[simp] theorem zipHalves_pushValues (as bs : List Symbol) :
    (zipHalves as bs).filterMap ZipLetter.pushValue = bs := by
  induction as generalizing bs with
  | nil => simp [List.filterMap_map, Function.comp_def, ZipLetter.pushValue]
  | cons a as ih =>
    cases bs with
    | nil => simp [List.filterMap_map, Function.comp_def, ZipLetter.pushValue]
    | cons b bs => simp [ZipLetter.pushValue, ih]

private def readPushes : Word Symbol → Option (List Symbol)
  | [] => some []
  | .pop _ :: _ => none
  | .push a :: w => (readPushes w).map (a :: ·)

private theorem readPushes_map (bs : List Symbol) :
    readPushes (bs.map TraceOp.push) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (readPushes (bs.map TraceOp.push)).map (b :: ·) = _
    rw [ih]
    rfl

private theorem readPushes_sound {w : Word Symbol} {bs : List Symbol}
    (read : readPushes w = some bs) : w = bs.map TraceOp.push := by
  induction w generalizing bs with
  | nil =>
    obtain rfl := Option.some.inj read
    rfl
  | cons op w ih =>
    cases op with
    | pop a => contradiction
    | push a =>
      change (readPushes w).map (a :: ·) = _ at read
      obtain ⟨vs,h,eq⟩ := Option.map_eq_some_iff.mp read
      rw [← eq, List.map_cons, ← ih h]

private def splitWord : Word Symbol → Option (List Symbol × List Symbol)
  | [] => some ([], [])
  | .pop a :: w => (splitWord w).map fun (ps, qs) => (a :: ps, qs)
  | .push b :: w => (readPushes w).map fun qs => ([], b :: qs)

private theorem splitWord_blocks (ps qs : List Symbol) :
    splitWord (ps.map TraceOp.pop ++ qs.map TraceOp.push) = some (ps, qs) := by
  induction ps with
  | nil =>
    cases qs with
    | nil => rfl
    | cons b qs =>
      change (readPushes (qs.map TraceOp.push)).map (fun vs => ([], b :: vs)) = _
      rw [readPushes_map]
      rfl
  | cons a ps ih =>
    change (splitWord (ps.map TraceOp.pop ++ qs.map TraceOp.push)).map
      (fun p => (a :: p.1, p.2)) = _
    rw [ih]
    rfl

private theorem splitWord_sound {w : Word Symbol} {ps qs : List Symbol}
    (split : splitWord w = some (ps, qs)) : w = ps.map TraceOp.pop ++ qs.map TraceOp.push := by
  induction w generalizing ps qs with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj split)
    rfl
  | cons op w ih =>
    cases op with
    | pop a =>
      change (splitWord w).map (fun p => (a :: p.1, p.2)) = _ at split
      obtain ⟨⟨us,vs⟩,h,eq⟩ := Option.map_eq_some_iff.mp split
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a :: us,vs) = (ps,qs) from eq)
      exact congrArg (TraceOp.pop a :: ·) (ih h)
    | push b =>
      change (readPushes w).map (fun vs => ([], b :: vs)) = _ at split
      obtain ⟨vs,h,eq⟩ := Option.map_eq_some_iff.mp split
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show ([], b :: vs) = (ps,qs) from eq)
      exact congrArg (TraceOp.push b :: ·) (readPushes_sound h)

def zipWord (w : Word Symbol) : Option (ZipWord Symbol) :=
  (splitWord w).map fun (ps, qs) => zipHalves ps.reverse qs

@[simp] theorem zipWord_blocks (ps qs : List Symbol) :
    zipWord (ps.map TraceOp.pop ++ qs.map TraceOp.push) = some (zipHalves ps.reverse qs) := by
  simp [zipWord, splitWord_blocks]

theorem zipWord_only_pops (ps : List Symbol) :
    zipWord (ps.map TraceOp.pop) = some (ps.reverse.map .popOnly) := by
  simpa using zipWord_blocks ps []

theorem zipWord_only_pushes (qs : List Symbol) :
    zipWord (qs.map TraceOp.push) = some (qs.map .pushOnly) := by
  simpa using zipWord_blocks [] qs

theorem zipWord_eq_some_iff {w : Word Symbol} {z : ZipWord Symbol} :
    zipWord w = some z ↔ ∃ ps qs : List Symbol,
      w = ps.map TraceOp.pop ++ qs.map TraceOp.push ∧ z = zipHalves ps.reverse qs := by
  constructor
  · intro h
    obtain ⟨⟨ps,qs⟩,split,eq⟩ := Option.map_eq_some_iff.mp h
    exact ⟨ps,qs,splitWord_sound split,eq.symm⟩
  · rintro ⟨ps,qs,rfl,rfl⟩
    exact zipWord_blocks ps qs

theorem zipWord_defined_iff {w : Word Symbol} : (∃ z, zipWord w = some z) ↔ w ∈ PopPushWords := by
  rw [mem_popPushWords_iff]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨ps,qs,eq,_⟩ := zipWord_eq_some_iff.mp h
    exact ⟨ps,qs,eq⟩
  · rintro ⟨ps,qs,rfl⟩
    exact ⟨_,zipWord_blocks ps qs⟩

theorem zipWord_none_iff {w : Word Symbol} : zipWord w = none ↔ w ∉ PopPushWords := by
  rw [← zipWord_defined_iff]
  cases zipWord w <;> simp

@[simp] theorem zipWord_nil : zipWord ([] : Word Symbol) = some [] := rfl

theorem zipWord_pair (ps qs : List Symbol) (a b : Symbol) :
    zipWord (ps.map TraceOp.pop ++ .pop a :: .push b :: qs.map TraceOp.push) =
      (zipWord (ps.map TraceOp.pop ++ qs.map TraceOp.push)).map (.paired a b :: ·) := by
  have shape : ps.map TraceOp.pop ++ .pop a :: .push b :: qs.map TraceOp.push =
      (ps ++ [a]).map TraceOp.pop ++ (b :: qs).map TraceOp.push := by simp
  rw [shape, zipWord_blocks, zipWord_blocks]
  simp

theorem zipWord_pop (ps : List Symbol) (a : Symbol) :
    zipWord (ps.map TraceOp.pop ++ [.pop a]) =
      (zipWord (ps.map TraceOp.pop)).map (.popOnly a :: ·) := by
  have eq := zipWord_blocks ps ([] : List Symbol)
  simp only [List.map_nil, List.append_nil] at eq
  simpa using (show zipWord ((ps ++ [a]).map TraceOp.pop ++ ([] : List Symbol).map TraceOp.push) =
      _ from (zipWord_blocks _ _).trans (by rw [eq]; simp))

theorem zipWord_push (a : Symbol) (qs : List Symbol) :
    zipWord (.push a :: qs.map TraceOp.push) =
      (zipWord (qs.map TraceOp.push)).map (.pushOnly a :: ·) := by
  have rest := zipWord_blocks ([] : List Symbol) qs
  have full := zipWord_blocks ([] : List Symbol) (a :: qs)
  simpa using (full.trans (by rw [show zipWord (qs.map TraceOp.push) = _ from rest]; rfl))

/-- Decode any paired word. Round trips below concern the image of zipping,
where one-sided letters occur only as trailing padding. -/
def unzipWord (z : ZipWord Symbol) : Word Symbol :=
  (z.filterMap ZipLetter.popValue).reverse.map TraceOp.pop ++
    (z.filterMap ZipLetter.pushValue).map TraceOp.push

theorem unzip_zipWord {w : Word Symbol} {z : ZipWord Symbol} (h : zipWord w = some z) :
    unzipWord z = w := by
  obtain ⟨ps,qs,rfl,rfl⟩ := zipWord_eq_some_iff.mp h
  simp [unzipWord]

theorem zip_unzip_on_image {w : Word Symbol} {z : ZipWord Symbol} (h : zipWord w = some z) :
    zipWord (unzipWord z) = some z := by rw [unzip_zipWord h, h]

theorem zipWord_injective {u v : Word Symbol} {z : ZipWord Symbol}
    (hu : zipWord u = some z) (hv : zipWord v = some z) : u = v :=
  (unzip_zipWord hu).symm.trans (unzip_zipWord hv)

def popCount (w : Word Symbol) : Nat :=
  (w.filter fun op => match op with | .pop _ => true | .push _ => false).length

def pushCount (w : Word Symbol) : Nat :=
  (w.filter fun op => match op with | .push _ => true | .pop _ => false).length

theorem zipWord_length {w : Word Symbol} {z : ZipWord Symbol} (h : zipWord w = some z) :
    z.length = max (popCount w) (pushCount w) := by
  obtain ⟨ps,qs,rfl,rfl⟩ := zipWord_eq_some_iff.mp h
  simp [zipHalves_length, popCount, pushCount, List.filter_append, List.filter_map, Function.comp_def]

def zipLanguage (L : Language (TraceOp Symbol)) : Language (ZipLetter Symbol) :=
  {z | ∃ w ∈ L, zipWord w = some z}

/-- StacKAT Lemma 3.2. Zipping already performs the language restriction. -/
theorem lemma_3_2 (L : Language (TraceOp Symbol)) : zipLanguage (filterLanguage L) = zipLanguage L := by
  apply Language.ext
  intro z
  constructor
  · rintro ⟨w,⟨mem,_⟩,eq⟩
    exact ⟨w,mem,eq⟩
  · rintro ⟨w,mem,eq⟩
    exact ⟨w,⟨mem,zipWord_defined_iff.mp ⟨z,eq⟩⟩,eq⟩

/-- StacKAT Lemma 3.3, for arbitrary filtered languages. -/
theorem lemma_3_3 (L M : Language (TraceOp Symbol)) (hL : L ≤ PopPushWords) (hM : M ≤ PopPushWords) :
    zipLanguage L = zipLanguage M ↔ L = M := by
  have recover : ∀ {A B : Language (TraceOp Symbol)}, A ≤ PopPushWords →
      zipLanguage A = zipLanguage B → A ≤ B := by
    intro A B filtered eq w mem
    obtain ⟨z,hw⟩ := zipWord_defined_iff.mpr (filtered mem)
    have zipped : z ∈ zipLanguage A := ⟨w,mem,hw⟩
    rw [eq] at zipped
    obtain ⟨u,hu,zipu⟩ := zipped
    exact zipWord_injective zipu hw ▸ hu
  exact ⟨fun eq => le_antisymm (recover hL eq) (recover hM eq.symm), fun eq => congrArg zipLanguage eq⟩

end StacKATLean.PushPop
