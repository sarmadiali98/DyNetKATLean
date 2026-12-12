import StacKATLean.PushPop.ZipWords

namespace StacKATLean.PushPop

open DyNetKAT.NetKAT KATLean Relation

variable {Symbol : Type}

/-- Figure 4 inserts a partial identity at the boundary between the
all-pop prefix and all-push suffix. -/
inductive Inserts : Word Symbol → Word Symbol → Prop
  | middle (ps qs : List Symbol) (v : Symbol) :
      Inserts (ps.map TraceOp.pop ++ qs.map TraceOp.push)
        (ps.map TraceOp.pop ++ .pop v :: .push v :: qs.map TraceOp.push)

abbrev Insertions {Symbol : Type} := ReflTransGen (@Inserts Symbol)

/-- Includes the original language, even words outside the insertion domain. -/
def poppush (L : Language (TraceOp Symbol)) : Language (TraceOp Symbol) :=
  {w | ∃ u ∈ L, Insertions u w}

theorem mem_poppush {L : Language (TraceOp Symbol)} {w : Word Symbol} :
    w ∈ poppush L ↔ ∃ u ∈ L, Insertions u w := Iff.rfl

theorem subset_poppush (L : Language (TraceOp Symbol)) : L ≤ poppush L :=
  fun _ mem => ⟨_,mem,.refl⟩

theorem mem_poppush_of_insertions {L : Language (TraceOp Symbol)} {u w : Word Symbol}
    (mem : u ∈ poppush L) (more : Insertions u w) : w ∈ poppush L := by
  obtain ⟨base,h,first⟩ := mem
  exact ⟨base,h,first.trans more⟩

theorem mem_poppush_of_inserts {L : Language (TraceOp Symbol)} {u w : Word Symbol}
    (mem : u ∈ poppush L) (step : Inserts u w) : w ∈ poppush L :=
  mem_poppush_of_insertions mem (.single step)

theorem poppush_idem (L : Language (TraceOp Symbol)) : poppush (poppush L) = poppush L := by
  apply le_antisymm _ (subset_poppush _)
  rintro w ⟨u,mem,more⟩
  exact mem_poppush_of_insertions mem more

theorem poppush_mono : Monotone (@poppush Symbol) := by
  rintro L M sub w ⟨u,mem,steps⟩
  exact ⟨u,sub mem,steps⟩

theorem Inserts.source_valid {u w : Word Symbol} (h : Inserts u w) : u ∈ PopPushWords := by
  cases h with
  | middle ps qs v => exact mem_popPushWords_iff.mpr ⟨ps,qs,rfl⟩

theorem Inserts.target_valid {u w : Word Symbol} (h : Inserts u w) : w ∈ PopPushWords := by
  cases h with
  | middle ps qs v => exact mem_popPushWords_iff.mpr ⟨ps ++ [v],v :: qs,by simp⟩

theorem poppush_subset_popPushWords {L : Language (TraceOp Symbol)} (filtered : L ≤ PopPushWords) :
    poppush L ≤ PopPushWords := by
  rintro w ⟨u,mem,steps⟩
  cases steps with
  | refl => exact filtered mem
  | tail _ step => exact step.target_valid

variable {schema : PacketSchema}

theorem wordSem_insert_le (x y : Word Symbol) (v : Symbol) :
    wordSem (schema := schema) (x ++ .pop v :: .push v :: y) ≤ wordSem (x ++ y) := by
  have pair : wordSem (schema := schema) [.pop v,.push v] ≤ 1 := by
    change opSem (.pop v) * (opSem (.push v) * 1) ≤ _
    rw [mul_one]
    exact pop_push_le_one v
  change wordSem (x ++ ([TraceOp.pop v,.push v] ++ y)) ≤ _
  rw [wordSem_append, wordSem_append [.pop v,.push v], wordSem_append]
  simpa only [one_mul] using mul_le_mul_left' (mul_le_mul_right' pair (wordSem y)) (wordSem x)

theorem wordSem_le_of_insertions {u w : Word Symbol} (steps : Insertions u w) :
    wordSem (schema := schema) w ≤ wordSem u := by
  induction steps with
  | refl => exact le_rfl
  | tail _ step ih =>
    cases step with
    | middle ps qs v => exact (wordSem_insert_le _ _ v).trans ih

theorem languageSem_poppush (L : Language (TraceOp Symbol)) :
    languageSem (schema := schema) (poppush L) = languageSem L := by
  apply Rel.ext_holds
  intro s t
  constructor
  · rintro ⟨w,⟨u,mem,steps⟩,run⟩
    exact ⟨u,mem,Rel.le_iff.mp (wordSem_le_of_insertions steps) s t run⟩
  · rintro ⟨w,mem,run⟩
    exact ⟨w,subset_poppush L mem,run⟩

/-- The diagonal map of the entire value universe into the zipped alphabet. -/
def matchingLetter (v : Symbol) : ZipLetter Symbol := .paired v v

def matchingLetters : Language (ZipLetter Symbol) :=
  {w | ∃ v, w = [matchingLetter v]}

def matchingStar : Language (ZipLetter Symbol) := KStar.kstar matchingLetters

theorem mem_matchingStar_iff {z : ZipWord Symbol} :
    z ∈ matchingStar ↔ ∃ vs : List Symbol, z = vs.map matchingLetter := by
  constructor
  · intro h
    obtain ⟨words,rfl,each⟩ := Language.mem_kstar.mp h
    clear h
    induction words with
    | nil => exact ⟨[],rfl⟩
    | cons word rest ih =>
      obtain ⟨v,rfl⟩ := each word List.mem_cons_self
      obtain ⟨vs,eq⟩ := ih (fun w hw => each w (List.mem_cons_of_mem _ hw))
      exact ⟨v :: vs,congrArg (matchingLetter v :: ·) eq⟩
  · rintro ⟨vs,rfl⟩
    induction vs with
    | nil => exact Language.nil_mem_kstar _
    | cons v vs ih =>
      obtain ⟨words,eq,each⟩ := Language.mem_kstar.mp ih
      exact ⟨[matchingLetter v] :: words,congrArg (matchingLetter v :: ·) eq,
        List.forall_mem_cons.mpr ⟨⟨v,rfl⟩,each⟩⟩

theorem mem_matchingStar_iff_all {z : ZipWord Symbol} :
    z ∈ matchingStar ↔ ∀ a ∈ z, ∃ v, a = matchingLetter v := by
  rw [mem_matchingStar_iff]
  constructor
  · rintro ⟨vs,rfl⟩ a ha
    obtain ⟨v,_,eq⟩ := List.mem_map.mp ha
    exact ⟨v,eq.symm⟩
  · intro all
    induction z with
    | nil => exact ⟨[],rfl⟩
    | cons a rest ih =>
      obtain ⟨v,rfl⟩ := all a List.mem_cons_self
      obtain ⟨vs,rfl⟩ := ih (fun a ha => all a (List.mem_cons_of_mem _ ha))
      exact ⟨v :: vs,rfl⟩

@[simp] theorem nil_mem_matchingStar : ([] : ZipWord Symbol) ∈ matchingStar :=
  mem_matchingStar_iff.mpr ⟨[],rfl⟩

theorem matchingStar_append {u v : ZipWord Symbol} (hu : u ∈ matchingStar) (hv : v ∈ matchingStar) :
    u ++ v ∈ matchingStar := by
  obtain ⟨as,rfl⟩ := mem_matchingStar_iff.mp hu
  obtain ⟨bs,rfl⟩ := mem_matchingStar_iff.mp hv
  exact mem_matchingStar_iff.mpr ⟨as ++ bs, List.map_append.symm⟩

private theorem zip_insertions {u w : Word Symbol} (steps : Insertions u w)
    {z : ZipWord Symbol} (zip : zipWord w = some z) :
    ∃ (vs : List Symbol) (z₀ : ZipWord Symbol), zipWord u = some z₀ ∧ z = vs.map matchingLetter ++ z₀ := by
  induction steps generalizing z with
  | refl => exact ⟨[],z,zip,rfl⟩
  | tail _ step ih =>
    cases step with
    | middle ps qs v =>
      rw [zipWord_pair, zipWord_blocks] at zip
      obtain ⟨vs,z₀,base,eq⟩ := ih (zipWord_blocks ps qs)
      exact ⟨v :: vs,z₀,base,(Option.some.inj zip).symm.trans (congrArg (matchingLetter v :: ·) eq)⟩

/-- The reverse direction inserts the desired prefix from its last
letter to its first, since every insertion becomes the new head. -/
theorem insert_matching_prefix (L : Language (TraceOp Symbol)) (vs : List Symbol)
    {z : ZipWord Symbol} (base : z ∈ zipLanguage L) :
    vs.map matchingLetter ++ z ∈ zipLanguage (poppush L) := by
  induction vs with
  | nil =>
    obtain ⟨w,mem,eq⟩ := base
    exact ⟨w,subset_poppush L mem,eq⟩
  | cons v vs ih =>
    obtain ⟨w,mem,eq⟩ := ih
    obtain ⟨ps,qs,rfl,_⟩ := zipWord_eq_some_iff.mp eq
    refine ⟨ps.map TraceOp.pop ++ .pop v :: .push v :: qs.map TraceOp.push,
      mem_poppush_of_inserts mem (Inserts.middle ps qs v),?_⟩
    rw [zipWord_pair, eq]
    rfl

/-- StacKAT Lemma 3.4 for arbitrary languages and symbol types. -/
theorem lemma_3_4 (L : Language (TraceOp Symbol)) :
    zipLanguage (poppush L) = matchingStar * zipLanguage L := by
  apply Language.ext
  intro z
  constructor
  · rintro ⟨w,⟨u,mem,steps⟩,zip⟩
    obtain ⟨vs,z₀,base,rfl⟩ := zip_insertions steps zip
    exact Language.append_mem_mul (mem_matchingStar_iff.mpr ⟨vs,rfl⟩) ⟨u,mem,base⟩
  · intro h
    obtain ⟨u,hu,v,hv,rfl⟩ := Language.mem_mul.mp h
    obtain ⟨vs,rfl⟩ := mem_matchingStar_iff.mp hu
    exact insert_matching_prefix L vs hv

end StacKATLean.PushPop
