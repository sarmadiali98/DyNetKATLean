import NetKATLean.Full.Semantics

namespace DyNetKAT.NetKAT.Full

variable {schema : PacketSchema}

/-- Snapshots occur in execution order. The final packet is separate from
the snapshots and the input history's tail is immaterial to execution. -/
inductive Emits : Program schema → schema.Packet → List schema.Packet → schema.Packet → Prop
  | id (x) : Emits .id x [] x
  | test {a x} : a.eval x = true → Emits (.test a) x [] x
  | completeTest {a x} : holdsComplete a x → Emits (.completeTest a) x [] x
  | assign (f : schema.Field) (v : schema.Value f) (x) :
      Emits (.assign1 f v) x [] (schema.model.update f v x)
  | dup (x) : Emits .dup x [x] x
  | left {p q x s y} : Emits p x s y → Emits (.union p q) x s y
  | right {p q x s y} : Emits q x s y → Emits (.union p q) x s y
  | seq {p q x s y t z} :
      Emits p x s y → Emits q y t z → Emits (.seq p q) x (s ++ t) z
  | starZero (p) (x) : Emits (.star p) x [] x
  | starStep {p x s y t z} :
      Emits (.star p) x s y → Emits p y t z → Emits (.star p) x (s ++ t) z

/-- Each new snapshot is pushed onto the history tail. -/
def traceOutput (tail snapshots : List schema.Packet) (final : schema.Packet) :
    History schema.Packet := ⟨final, snapshots.reverse ++ tail⟩

theorem Emits.sound {p : Program schema} {x s y} (h : Emits p x s y)
    (tail : List schema.Packet) :
    (denote p).holds ⟨x, tail⟩ (traceOutput tail s y) := by
  induction h generalizing tail with
  | id => rfl
  | test h => exact ⟨(satHistory_iff_eval _ _).mpr h, rfl⟩
  | completeTest h => exact ⟨h, rfl⟩
  | assign => rfl
  | dup => rfl
  | left _ ih => exact Or.inl (ih tail)
  | right _ ih => exact Or.inr (ih tail)
  | @seq _ _ _ s _ _ _ _ _ ih₁ ih₂ =>
      refine ⟨_, ih₁ tail, ?_⟩
      simpa [traceOutput, List.reverse_append, List.append_assoc] using ih₂ (s.reverse ++ tail)
  | starZero => exact Relation.ReflTransGen.refl
  | @starStep _ _ s _ _ _ _ _ ih₁ ih₂ =>
      exact Relation.ReflTransGen.tail (ih₁ tail)
        (by simpa [traceOutput, List.reverse_append, List.append_assoc] using ih₂ (_ ++ tail))

theorem denote_iff_emits (p : Program schema) (h k : History schema.Packet) :
    (denote p).holds h k ↔
      ∃ snapshots, Emits p h.head snapshots k.head ∧
        k = traceOutput h.tail snapshots k.head := by
  constructor
  · intro run
    induction p generalizing h k with
    | drop => exact False.elim run
    | id =>
        change h = k at run
        subst k
        exact ⟨[], .id _, by cases h; rfl⟩
    | test a =>
        obtain ⟨ok, eq⟩ := run
        subst k
        exact ⟨[], .test ((satHistory_iff_eval _ _).mp ok), by cases h; rfl⟩
    | completeTest a =>
        obtain ⟨ok, eq⟩ := run
        subst k
        exact ⟨[], .completeTest ok, by cases h; rfl⟩
    | assign1 f v =>
        change k = ⟨schema.model.update f v h.head, h.tail⟩ at run
        subst k
        exact ⟨[], .assign f v _, rfl⟩
    | dup =>
        rw [denote_dup] at run
        subst k
        exact ⟨[h.head], .dup _, rfl⟩
    | union p q ihp ihq =>
        rcases run with hp | hq
        · obtain ⟨s, hs, he⟩ := ihp h k hp
          exact ⟨s, .left hs, he⟩
        · obtain ⟨s, hs, he⟩ := ihq h k hq
          exact ⟨s, .right hs, he⟩
    | seq p q ihp ihq =>
        obtain ⟨mid, hp, hq⟩ := run
        obtain ⟨s, hs, es⟩ := ihp h mid hp
        obtain ⟨t, ht, et⟩ := ihq mid k hq
        refine ⟨s ++ t, .seq hs ht, ?_⟩
        rw [et]
        simp [traceOutput, congrArg History.tail es, List.reverse_append, List.append_assoc]
    | star p ih =>
        change Relation.ReflTransGen (denote p).holds h k at run
        induction run with
        | refl => exact ⟨[], .starZero p _, by cases h; rfl⟩
        | @tail mid last _ step prev =>
            obtain ⟨s, hs, es⟩ := prev
            obtain ⟨t, ht, et⟩ := ih mid last step
            refine ⟨s ++ t, .starStep hs ht, ?_⟩
            rw [et]
            simp [traceOutput, congrArg History.tail es, List.reverse_append, List.append_assoc]
  · rintro ⟨s, hs, he⟩
    have result := hs.sound h.tail
    rw [← he] at result
    cases h
    exact result

/-- A singleton input history determines exactly one trace for each
output history, with the emitted snapshots read from its tail in reverse. -/
theorem denote_singleton_iff_emits (p : Program schema) (x : schema.Packet)
    (snapshots : List schema.Packet) (y : schema.Packet) :
    (denote p).holds ⟨x, []⟩ (traceOutput [] snapshots y) ↔ Emits p x snapshots y := by
  rw [denote_iff_emits]
  constructor
  · rintro ⟨other, accepted, output⟩
    have same := congrArg History.tail output
    have rev : snapshots.reverse = other.reverse := by
      simpa [traceOutput] using same
    have words : snapshots = other := by
      simpa using congrArg List.reverse rev
    simpa [traceOutput, words] using accepted
  · intro accepted
    exact ⟨snapshots, accepted, rfl⟩

/-- Trace equivalence is exact for all incoming history tails. -/
theorem denote_eq_iff_emits (p q : Program schema) :
    denote p = denote q ↔ ∀ x snapshots y, Emits p x snapshots y ↔ Emits q x snapshots y := by
  constructor
  · intro eq x snapshots y
    rw [← denote_singleton_iff_emits p, ← denote_singleton_iff_emits q, eq]
  · intro agree
    cases hp : denote p with
    | mk left =>
      cases hq : denote q with
      | mk right =>
        congr 1
        funext h k
        apply propext
        have point : (denote p).holds h k ↔ (denote q).holds h k := by
          rw [denote_iff_emits, denote_iff_emits]
          exact exists_congr fun snapshots =>
            and_congr_left' (agree h.head snapshots k.head)
        simpa [hp, hq] using point

end DyNetKAT.NetKAT.Full
