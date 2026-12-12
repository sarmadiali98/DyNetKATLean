import StacKATLean.PushPop.PopPush

namespace StacKATLean.PushPop

open DyNetKAT.NetKAT KATLean Relation

variable {Symbol : Type} {schema : PacketSchema}

/-- Consume the old stack top first and reconstruct the new stack bottom first. -/
def stackWord (input output : List Symbol) : Word Symbol :=
  input.map TraceOp.pop ++ output.reverse.map TraceOp.push

/-- The paper's exact-stack relation with its unique empty header omitted. -/
def exactStackSem (L : Language (TraceOp Symbol)) : Rel (List Symbol) :=
  ⟨fun s t => stackWord s t ∈ L⟩

/-- Lift the exact-stack relation to packet states by retaining the header. -/
def exactStateSem (L : Language (TraceOp Symbol)) : Rel (State schema Symbol) :=
  ⟨fun x y => x.1 = y.1 ∧ (exactStackSem L).holds x.2 y.2⟩

theorem wordSem_pops (pops : List Symbol) (x y : State schema Symbol) :
    (wordSem (pops.map TraceOp.pop)).holds x y ↔
      x.1 = y.1 ∧ x.2 = pops ++ y.2 := by
  induction pops generalizing x y with
  | nil =>
    change x = y ↔ x.1 = y.1 ∧ x.2 = y.2
    exact ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,
      fun ⟨head,stack⟩ => Prod.ext head stack⟩
  | cons v pops ih =>
    change (∃ z : State schema Symbol, x = (z.1,v :: z.2) ∧
      (wordSem (pops.map TraceOp.pop)).holds z y) ↔ _
    constructor
    · rintro ⟨z,eq,rest⟩
      obtain ⟨head,stack⟩ := (ih z y).mp rest
      rw [eq]
      exact ⟨head,congrArg (v :: ·) stack⟩
    · rintro ⟨head,stack⟩
      exact ⟨(x.1,pops ++ y.2),Prod.ext rfl stack,(ih _ _).mpr ⟨head,rfl⟩⟩

theorem wordSem_pushes (pushes : List Symbol) (x y : State schema Symbol) :
    (wordSem (pushes.reverse.map TraceOp.push)).holds x y ↔
      x.1 = y.1 ∧ y.2 = pushes ++ x.2 := by
  induction pushes generalizing x y with
  | nil =>
    change x = y ↔ x.1 = y.1 ∧ y.2 = x.2
    exact ⟨fun h => ⟨congrArg Prod.fst h,(congrArg Prod.snd h).symm⟩,
      fun ⟨head,stack⟩ => Prod.ext head stack.symm⟩
  | cons v pushes ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,wordSem_append,wordSem_singleton]
    change (∃ z : State schema Symbol, (wordSem (pushes.reverse.map TraceOp.push)).holds x z ∧
      y = (z.1,v :: z.2)) ↔ _
    constructor
    · rintro ⟨z,rest,rfl⟩
      obtain ⟨head,stack⟩ := (ih x z).mp rest
      exact ⟨head,congrArg (v :: ·) stack⟩
    · rintro ⟨head,stack⟩
      exact ⟨(x.1,pushes ++ x.2),(ih _ _).mpr ⟨rfl,rfl⟩,Prod.ext head.symm stack⟩

/-- A pop-then-push trace changes only the specified stack prefix. -/
theorem wordSem_stackWord (pops pushes : List Symbol) (x y : State schema Symbol) :
    (wordSem (stackWord pops pushes)).holds x y ↔
      x.1 = y.1 ∧ ∃ residual, x.2 = pops ++ residual ∧ y.2 = pushes ++ residual := by
  rw [stackWord, wordSem_append, Rel.mul_holds]
  constructor
  · rintro ⟨z,first,last⟩
    obtain ⟨h₁,s₁⟩ := (wordSem_pops pops x z).mp first
    obtain ⟨h₂,s₂⟩ := (wordSem_pushes pushes z y).mp last
    exact ⟨h₁.trans h₂,z.2,s₁,s₂⟩
  · rintro ⟨head,r,input,output⟩
    exact ⟨(x.1,r),(wordSem_pops _ _ _).mpr ⟨rfl,input⟩,
      (wordSem_pushes _ _ _).mpr ⟨head,output⟩⟩

theorem stackWord_mem_popPushWords (s t : List Symbol) : stackWord s t ∈ PopPushWords :=
  mem_popPushWords_iff.mpr ⟨s,t.reverse,rfl⟩

theorem exists_stackWord_iff {w : Word Symbol} :
    (∃ s t : List Symbol, w = stackWord s t) ↔ w ∈ PopPushWords := by
  constructor
  · rintro ⟨s,t,rfl⟩
    exact stackWord_mem_popPushWords s t
  · intro h
    obtain ⟨ps,qs,rfl⟩ := mem_popPushWords_iff.mp h
    exact ⟨ps,qs.reverse,by simp [stackWord]⟩

/-- The two projections of a zipped word recover both stacks uniquely. -/
theorem stackWord_injective :
    Function.Injective (fun p : List Symbol × List Symbol => stackWord p.1 p.2) := by
  rintro ⟨s,t⟩ ⟨u,v⟩ eq
  have zipped := congrArg zipWord eq
  change zipWord (stackWord s t) = zipWord (stackWord u v) at zipped
  simp only [stackWord,zipWord_blocks,Option.some.injEq] at zipped
  have pops := congrArg (List.filterMap ZipLetter.popValue) zipped
  have pushes := congrArg (List.filterMap ZipLetter.pushValue) zipped
  simp at pops pushes
  exact Prod.ext pops pushes

/-- Insert the preserved suffix one symbol at a time, top first. -/
theorem insertions_stackWord_suffix (s t residual : List Symbol) :
    Insertions (stackWord s t) (stackWord (s ++ residual) (t ++ residual)) := by
  induction residual generalizing s t with
  | nil => simp only [List.append_nil]; exact .refl
  | cons v residual ih =>
    have first : Inserts (stackWord s t) (stackWord (s ++ [v]) (t ++ [v])) := by
      simpa [stackWord,List.reverse_append] using Inserts.middle s t.reverse v
    have rest := ih (s ++ [v]) (t ++ [v])
    simpa [List.append_assoc] using rest.head first

/-- Exact execution consumes and reconstructs the whole stack. -/
theorem exactStateSem_le_languageSem (L : Language (TraceOp Symbol)) :
    exactStateSem (schema := schema) L ≤ languageSem L := by
  apply Rel.le_iff.mpr
  rintro x y ⟨head,mem⟩
  exact ⟨stackWord x.2 y.2,mem,(wordSem_stackWord _ _ _ _).mpr
    ⟨head,[],by simp,by simp⟩⟩

/-- For any insertion-closed filtered language, execution with a residual
suffix has a witness consuming and reconstructing the entire stack. -/
theorem languageSem_eq_exactStateSem (L : Language (TraceOp Symbol))
    (filtered : L ≤ PopPushWords) (closed : poppush L = L) :
    languageSem (schema := schema) L = exactStateSem L := by
  apply le_antisymm _ (exactStateSem_le_languageSem L)
  apply Rel.le_iff.mpr
  rintro x y ⟨w,mem,run⟩
  obtain ⟨s,t,rfl⟩ := exists_stackWord_iff.mpr (filtered mem)
  obtain ⟨head,residual,input,output⟩ := (wordSem_stackWord s t x y).mp run
  have enlarged : stackWord (s ++ residual) (t ++ residual) ∈ poppush L :=
    ⟨stackWord s t,mem,insertions_stackWord_suffix s t residual⟩
  rw [closed,← input,← output] at enlarged
  exact ⟨head,enlarged⟩

/-- Lemma 3.11 in the paper's stack-only model. -/
theorem lemma_3_11 (L M : Language (TraceOp Symbol)) (hL : L ≤ PopPushWords)
    (hM : M ≤ PopPushWords) : exactStackSem L = exactStackSem M ↔ L = M := by
  have recover : ∀ {A B : Language (TraceOp Symbol)}, A ≤ PopPushWords →
      exactStackSem A = exactStackSem B → A ≤ B := by
    intro A B filtered eq w mem
    obtain ⟨s,t,rfl⟩ := exists_stackWord_iff.mpr (filtered mem)
    have h : (exactStackSem A).holds s t := mem
    rw [eq] at h
    exact h
  exact ⟨fun eq => le_antisymm (recover hL eq) (recover hM eq.symm),congrArg exactStackSem⟩

/-- Equality of lifted exact semantics reflects equality of stack
relations whenever there is a header on which to test them. -/
theorem exactStateSem_eq_iff (header : schema.Packet) (L M : Language (TraceOp Symbol)) :
    exactStateSem (schema := schema) L = exactStateSem M ↔ exactStackSem L = exactStackSem M := by
  constructor
  · intro eq
    apply Rel.ext_holds
    intro s t
    have diagonal : (exactStateSem L).holds (header,s) (header,t) ↔
        (exactStateSem M).holds (header,s) (header,t) := by rw [eq]
    exact ⟨fun h => (diagonal.mp ⟨rfl,h⟩).2,fun h => (diagonal.mpr ⟨rfl,h⟩).2⟩
  · intro eq
    apply Rel.ext_holds
    intro x y
    change (x.1 = y.1 ∧ (exactStackSem L).holds x.2 y.2) ↔
      (x.1 = y.1 ∧ (exactStackSem M).holds x.2 y.2)
    rw [eq]

end StacKATLean.PushPop
