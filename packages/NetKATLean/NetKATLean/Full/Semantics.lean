import KATLean.Relation
import NetKATLean.Core.HistorySemantics
import NetKATLean.Full.Syntax

namespace DyNetKAT.NetKAT.Full

open KATLean

/-- The domain of Anderson et al., NetKAT (POPL 2014), §3 and Figure 2,
is exactly the subtype of nonempty packet lists. The tail of a singleton
is empty. Every finite tail is allowed. -/
def historyEquivNonemptyList (P : Type) : History P ≃ {l : List P // l ≠ []} where
  toFun h := ⟨h.toList, h.toList_ne_nil⟩
  invFun
    | ⟨[], nonempty⟩ => False.elim (nonempty rfl)
    | ⟨p :: t, _⟩ => ⟨p, t⟩
  left_inv := by rintro ⟨p, t⟩; rfl
  right_inv := by
    rintro ⟨l, nonempty⟩
    cases l with
    | nil => exact (nonempty rfl).elim
    | cons p t => rfl

variable {schema : PacketSchema}

/-- Figure 2 denotation over nonempty histories. Multiplication executes
left to right and star is reflexive-transitive closure. Assignment
replaces the head and duplication inserts a snapshot into the tail. -/
def denote : Program schema → Rel (History schema.Packet)
  | .drop => 0
  | .id => 1
  | .test a => Rel.test {h | satHistory a h}
  | .completeTest packet => Rel.test {h | holdsComplete packet h.head}
  | .assign1 f v => Rel.action fun h => ⟨schema.model.update f v h.head, h.tail⟩
  | .union p q => denote p + denote q
  | .seq p q => denote p * denote q
  | .star p => KStar.kstar (denote p)
  | .dup => Rel.action fun h => h.prepend h.head

theorem denote_dup (h k : History schema.Packet) :
    (denote (.dup : Program schema)).holds h k ↔ k = h.prepend h.head := Iff.rfl

theorem dup_head_and_tail_length {h k : History schema.Packet}
    (step : (denote (.dup : Program schema)).holds h k) :
    k.head = h.head ∧ k.tail.length = h.tail.length + 1 := by
  rw [(denote_dup h k).mp step]
  exact ⟨rfl, rfl⟩

/-- The exact output after any finite number of duplications is reachable
under the star of duplication. -/
theorem dup_star_replicate (h : History schema.Packet) (n : Nat) :
    (denote (.star .dup : Program schema)).holds h
      ⟨h.head, List.replicate n h.head ++ h.tail⟩ := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    refine Relation.ReflTransGen.tail ih ?_
    change (⟨h.head, List.replicate (n + 1) h.head ++ h.tail⟩ : History _) =
      (⟨h.head, List.replicate n h.head ++ h.tail⟩ : History _).prepend h.head
    rw [List.replicate_succ]
    rfl

theorem dup_star_grows (h : History schema.Packet) (n : Nat) :
    ∃ k, (denote (.star .dup : Program schema)).holds h k ∧
      k.head = h.head ∧ k.tail.length = h.tail.length + n := by
  refine ⟨_, dup_star_replicate h n, rfl, ?_⟩
  simp [Nat.add_comm]

end DyNetKAT.NetKAT.Full
