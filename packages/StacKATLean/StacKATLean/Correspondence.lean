import StacKATLean.Compile

namespace StacKATLean

open DyNetKAT.NetKAT KATLean

noncomputable section

variable {schema : PacketSchema}

private def Simulates {A B : Type} (related : A → B → Prop) (r : Rel A) (s : Rel B) : Prop :=
  ∀ ⦃a b a'⦄, related a b → r.holds a a' → ∃ b', s.holds b b' ∧ related a' b'

private theorem Simulates.union {A B : Type} {R : A → B → Prop}
    {p q : Rel A} {p' q' : Rel B} (hp : Simulates R p p') (hq : Simulates R q q') :
    Simulates R (p + q) (p' + q') := by
  rintro a b out related (step | step)
  · obtain ⟨out', step', related'⟩ := hp related step
    exact ⟨out', Or.inl step', related'⟩
  · obtain ⟨out', step', related'⟩ := hq related step
    exact ⟨out', Or.inr step', related'⟩

private theorem Simulates.seq {A B : Type} {R : A → B → Prop}
    {p q : Rel A} {p' q' : Rel B} (hp : Simulates R p p') (hq : Simulates R q q') :
    Simulates R (p * q) (p' * q') := by
  rintro a b out related ⟨mid, first, last⟩
  obtain ⟨mid', first', relatedMid⟩ := hp related first
  obtain ⟨out', last', relatedOut⟩ := hq relatedMid last
  exact ⟨out', ⟨mid', first', last'⟩, relatedOut⟩

private theorem Simulates.star {A B : Type} {R : A → B → Prop}
    {p : Rel A} {q : Rel B} (sim : Simulates R p q) :
    Simulates R (KStar.kstar p) (KStar.kstar q) := by
  intro a b out related step
  change Relation.ReflTransGen p.holds a out at step
  induction step with
  | refl => exact ⟨b, Relation.ReflTransGen.refl, related⟩
  | tail _ last ih =>
    obtain ⟨mid', path, relatedMid⟩ := ih
    obtain ⟨out', last', relatedOut⟩ := sim relatedMid last
    exact ⟨out', Relation.ReflTransGen.tail path last', relatedOut⟩

private def Bisimulates {A B : Type} (R : A → B → Prop) (p : Rel A) (q : Rel B) : Prop :=
  Simulates R p q ∧ Simulates (fun b a => R a b) q p

private theorem bisim_test {A B : Type} {R : A → B → Prop} {a : Set A} {b : Set B}
    (agrees : ∀ x y, R x y → (x ∈ a ↔ y ∈ b)) :
    Bisimulates R (Rel.test a) (Rel.test b) := by
  constructor
  · rintro x y _ related ⟨accept, rfl⟩
    exact ⟨y, ⟨(agrees x y related).mp accept, rfl⟩, related⟩
  · rintro y x _ related ⟨accept, rfl⟩
    exact ⟨x, ⟨(agrees x y related).mpr accept, rfl⟩, related⟩

private theorem bisim_action {A B : Type} {R : A → B → Prop} {a : A → A} {b : B → B}
    (agrees : ∀ x y, R x y → R (a x) (b y)) :
    Bisimulates R (Rel.action a) (Rel.action b) := by
  constructor
  · rintro x y _ related rfl
    exact ⟨b y, rfl, agrees x y related⟩
  · rintro y x _ related rfl
    exact ⟨a x, rfl, agrees x y related⟩

private theorem popFree_bisim {Symbol : Type} (p : Program schema Symbol)
    (free : PopFree p) (s : List Symbol) :
    Bisimulates (fun x y : State schema Symbol => y = (x.1, x.2 ++ s)) (denote p) (denote p) := by
  induction p with
  | drop => exact ⟨fun _ _ _ _ step => step.elim, fun _ _ _ _ step => step.elim⟩
  | id =>
    constructor
    · rintro x y _ related rfl
      exact ⟨y, rfl, related⟩
    · rintro y x _ related rfl
      exact ⟨x, rfl, related⟩
  | test f v =>
    apply bisim_test
    rintro x _ rfl
    rfl
  | assign f v | push v =>
    apply bisim_action
    rintro x _ rfl
    rfl
  | pop v => exact free.elim
  | union p q hp hq =>
    have left := hp free.1
    have right := hq free.2
    exact ⟨left.1.union right.1, left.2.union right.2⟩
  | seq p q hp hq =>
    have left := hp free.1
    have right := hq free.2
    exact ⟨left.1.seq right.1, left.2.seq right.2⟩
  | star p ih =>
    have body := ih free
    exact ⟨body.1.star, body.2.star⟩

/-- A pop-free StacKAT program can run over any suffix exactly as it
runs over the empty stack, with that suffix appended to its result. -/
theorem popFree_suffix_iff {Symbol : Type} (p : Program schema Symbol) (free : PopFree p)
    (a b : schema.Packet) (s out : List Symbol) :
    (denote p).holds (a, s) (b, out) ↔
      ∃ added, out = added ++ s ∧ (denote p).holds (a, []) (b, added) := by
  have sim := popFree_bisim p free s
  have forward : Simulates (fun x y : State schema Symbol => y = (x.1, x.2 ++ s))
      (denote p) (denote p) := sim.1
  have backward : Simulates (fun y x : State schema Symbol => y = (x.1, x.2 ++ s))
      (denote p) (denote p) := sim.2
  have related : (a, s) = (a, ([] : List Symbol) ++ s) := rfl
  constructor
  · intro step
    obtain ⟨⟨head, added⟩, step', eq⟩ := backward (b := (a, [])) related step
    obtain ⟨rfl, stack⟩ := Prod.mk.inj eq
    exact ⟨added, stack, step'⟩
  · rintro ⟨added, rfl, step⟩
    obtain ⟨_, step', rfl⟩ := forward (a := (a, [])) related step
    exact step'

/-- States agree on the current header and generated snapshots. Their
original history tail and original stack can be entirely independent. -/
private def Framed (t : List schema.Packet) (s : List (StackSymbol schema))
    (h : History schema.Packet) (x : State schema (StackSymbol schema)) : Prop :=
  ∃ p g, h = ⟨p, g ++ t⟩ ∧ x = (p, encodeTail g ++ s)

private theorem translate_bisim (p : Full.Program schema)
    (t : List schema.Packet) (s : List (StackSymbol schema)) :
    Bisimulates (Framed t s) (Full.denote p) (denote (translate p)) := by
  induction p with
  | drop =>
    exact ⟨fun _ _ _ _ step => step.elim, fun _ _ _ _ step => step.elim⟩
  | id =>
    constructor
    · rintro h x _ related rfl
      exact ⟨x, rfl, related⟩
    · rintro x h _ related rfl
      exact ⟨h, rfl, related⟩
  | test a =>
    have eq : denote (translate (.test a)) =
        Rel.test {x : State schema (StackSymbol schema) | satHistory a ⟨x.1, t⟩} := by
      apply Rel.ext_holds
      intro x y
      exact compilePredicate_correct a true x y t
    rw [eq]
    apply bisim_test
    rintro _ _ ⟨head, generated, rfl, rfl⟩
    exact (satHistory_iff_eval a _).trans (satHistory_iff_eval a ⟨head, t⟩).symm
  | completeTest packet =>
    have eq : denote (translate (.completeTest packet)) =
        Rel.test {x : State schema (StackSymbol schema) | holdsComplete packet x.1} :=
      Rel.ext_holds (compileCompleteTest_correct packet)
    rw [eq]
    apply bisim_test
    rintro _ _ ⟨_, _, rfl, rfl⟩
    rfl
  | assign1 f v =>
    apply bisim_action
    rintro _ _ ⟨head, generated, rfl, rfl⟩
    exact ⟨schema.model.update f v head, generated, rfl, rfl⟩
  | dup =>
    have eq : denote (translate (.dup : Full.Program schema)) =
        Rel.action (fun x => (x.1, encodeSnapshot x.1 ++ x.2)) :=
      Rel.ext_holds pushSnapshot_correct
    rw [eq]
    apply bisim_action
    rintro _ _ ⟨head, generated, rfl, rfl⟩
    refine ⟨head, head :: generated, rfl, ?_⟩
    simp [List.append_assoc]
  | union p q hp hq => exact ⟨hp.1.union hq.1, hp.2.union hq.2⟩
  | seq p q hp hq => exact ⟨hp.1.seq hq.1, hp.2.seq hq.2⟩
  | star p hp => exact ⟨hp.1.star, hp.2.star⟩

/-- Every source output retains its original tail after a sequence of newly
recorded snapshots. The same output header and snapshots are reachable on
top of any target stack. -/
theorem source_output (p : Full.Program schema) (a : schema.Packet)
    (t : List schema.Packet) (s : List (StackSymbol schema)) (h : History schema.Packet)
    (step : (Full.denote p).holds ⟨a, t⟩ h) :
    ∃ g, h.tail = g ++ t ∧ (denote (translate p)).holds (a, s) (h.head, encodeTail g ++ s) := by
  have related : Framed t s ⟨a, t⟩ (a, s) := ⟨a, [], rfl, rfl⟩
  obtain ⟨_, step', head, g, rfl, rfl⟩ := (translate_bisim p t s).1 related step
  exact ⟨g, rfl, step'⟩

/-- Every target output adds only complete snapshot blocks to its original
suffix. Its snapshots and output header are reachable over any source tail. -/
theorem target_output (p : Full.Program schema) (a : schema.Packet)
    (t : List schema.Packet) (s : List (StackSymbol schema)) (y : State schema (StackSymbol schema))
    (step : (denote (translate p)).holds (a, s) y) :
    ∃ g, y.2 = encodeTail g ++ s ∧ (Full.denote p).holds ⟨a, t⟩ ⟨y.1, g ++ t⟩ := by
  have related : Framed t s ⟨a, t⟩ (a, s) := ⟨a, [], rfl, rfl⟩
  obtain ⟨_, step', head, g, rfl, rfl⟩ := (translate_bisim p t s).2 related step
  exact ⟨g, rfl, step'⟩

theorem suffix_iff (p : Full.Program schema) (a b : schema.Packet)
    (t g : List schema.Packet) (s : List (StackSymbol schema)) :
    (Full.denote p).holds ⟨a, t⟩ ⟨b, g ++ t⟩ ↔
      (denote (translate p)).holds (a, s) (b, encodeTail g ++ s) := by
  constructor
  · intro step
    obtain ⟨g', same, step'⟩ := source_output p a t s _ step
    have : g = g' := List.append_inj_left' same rfl
    simpa [this] using step'
  · intro step
    obtain ⟨g', same, step'⟩ := target_output p a t s _ step
    have : g = g' := encodeTail_injective (List.append_inj_left' same rfl)
    simpa [this] using step'

theorem encodeHistory_iff (p : Full.Program schema) (h k : History schema.Packet) :
    (Full.denote p).holds h k ↔ (denote (translate p)).holds (encodeHistory h) (encodeHistory k) := by
  rcases h with ⟨a, t⟩
  rcases k with ⟨b, u⟩
  change (Full.denote p).holds ⟨a, t⟩ ⟨b, u⟩ ↔
    (denote (translate p)).holds (a, encodeTail t) (b, encodeTail u)
  constructor
  · intro step
    obtain ⟨g, same, step'⟩ := source_output p a t (encodeTail t) _ step
    change u = g ++ t at same
    rw [same, encodeTail_append]
    exact step'
  · intro step
    obtain ⟨g, same, step'⟩ := target_output p a t (encodeTail t) _ step
    have : u = g ++ t := encodeTail_injective (by simpa using same)
    simpa [this] using step'

theorem translate_equivalent_iff (p q : Full.Program schema) :
    Full.denote p = Full.denote q ↔ Equivalent (translate p) (translate q) := by
  constructor
  · intro eq
    apply Rel.ext_holds
    rintro ⟨a, s⟩ ⟨b, s'⟩
    rw [popFree_suffix_iff _ (translate_popFree p), popFree_suffix_iff _ (translate_popFree q)]
    apply exists_congr
    intro added
    apply and_congr_right
    intro _
    constructor
    · intro step
      obtain ⟨g, same, source⟩ := target_output p a [] [] _ step
      rw [eq] at source
      change added = encodeTail g ++ [] at same
      rw [same]
      exact (suffix_iff q a b [] g []).mp source
    · intro step
      obtain ⟨g, same, source⟩ := target_output q a [] [] _ step
      rw [← eq] at source
      change added = encodeTail g ++ [] at same
      rw [same]
      exact (suffix_iff p a b [] g []).mp source
  · intro eq
    apply Rel.ext_holds
    intro h k
    rw [encodeHistory_iff p, encodeHistory_iff q, show denote (translate p) = denote (translate q) from eq]

end

end StacKATLean
