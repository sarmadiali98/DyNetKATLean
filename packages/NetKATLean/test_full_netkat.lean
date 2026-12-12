import NetKATLean.Full

namespace DyNetKAT.NetKAT.Full

variable {schema : PacketSchema}

/-- A. Duplication of any nonempty history. -/
example (packet : schema.Packet) (tail : List schema.Packet) (k : History schema.Packet) :
    (denote (.dup : Program schema)).holds ⟨packet, tail⟩ k ↔
      k = ⟨packet, packet :: tail⟩ := Iff.rfl

/-- C. Assigning first records the updated packet. -/
private theorem assign_then_dup (f : schema.Field) (v : schema.Value f)
    (h k : History schema.Packet) :
    (denote (.seq (.assign1 f v) .dup)).holds h k ↔
      k = ⟨schema.model.update f v h.head, schema.model.update f v h.head :: h.tail⟩ := by
  change (∃ mid : History schema.Packet,
    mid = ⟨schema.model.update f v h.head, h.tail⟩ ∧ k = mid.prepend mid.head) ↔ _
  simp [History.prepend, History.toList]

/-- D. Duplicating first records the original packet. -/
example (f : schema.Field) (v : schema.Value f) (h k : History schema.Packet) :
    (denote (.seq .dup (.assign1 f v))).holds h k ↔
      k = ⟨schema.model.update f v h.head, h.head :: h.tail⟩ := by
  change (∃ mid : History schema.Packet, mid = h.prepend h.head ∧
    k = ⟨schema.model.update f v mid.head, mid.tail⟩) ↔ _
  simp [History.prepend, History.toList]

/-- B. The final heads agree, while the output with a snapshot is
unreachable by the single assignment. -/
example (f : schema.Field) (v w : schema.Value f) (h : History schema.Packet) :
    ∃ k l,
      (denote (.seq (.seq (.assign1 f v) .dup) (.assign1 f w))).holds h k ∧
      (denote (.assign1 f w)).holds h l ∧ k.head = l.head ∧
      k.tail ≠ l.tail ∧ ¬ (denote (.assign1 f w)).holds h k := by
  let updated := schema.model.update f v h.head
  let final := schema.model.update f w h.head
  have overwrite : schema.model.update f w updated = final := by
    change schema.model.update f w (schema.model.update f v h.head) =
      schema.model.update f w h.head
    apply schema.model.update_overwrite
  have tails : updated :: h.tail ≠ h.tail := by
    intro equal
    have lengths := congrArg List.length equal
    exact Nat.succ_ne_self _ lengths
  refine ⟨⟨final, updated :: h.tail⟩, ⟨final, h.tail⟩,
    ⟨⟨updated, updated :: h.tail⟩, (assign_then_dup f v _ _).mpr rfl, ?_⟩,
    rfl, rfl, tails, ?_⟩
  · exact congrArg (fun packet => (⟨packet, updated :: h.tail⟩ : History _)) overwrite.symm
  · intro equal
    exact tails (congrArg History.tail equal)

/-- E. Tests, complete tests, assignments, choice, sequence and nested star. -/
example (f : schema.Field) (v : schema.Value f) (a : Predicate schema)
    (packet : schema.Packet) (h k : History schema.Packet) :
    let p : NetKAT schema :=
      .star (.union (.seq (.test a) (.assign1 f v)) (.star (.completeTest packet)))
    (denote (embed p)).holds h k ↔ HistorySemantics p h k :=
  denote_embed_iff _ h k

/-- A mixed star can execute its duplicating, filtered branch. -/
example (f : schema.Field) (v : schema.Value f) (h : History schema.Packet)
    (accepted : h.head f = v) :
    (denote (.star (.union (.seq .dup (fieldTest f v)) (.assign1 f v)))).holds
      h (h.prepend h.head) :=
  Relation.ReflTransGen.single (Or.inl ⟨h.prepend h.head, rfl, accepted, rfl⟩)

/-- F. Duplication adds one snapshot and preserves the current packet. -/
example {h k : History schema.Packet}
    (step : (denote (.dup : Program schema)).holds h k) :
    k.head = h.head ∧ k.tail.length = h.tail.length + 1 :=
  dup_head_and_tail_length step

/-- G. The original theorem has its original type. -/
example (p : NetKAT) (h k : History) (step : HistorySemantics p h k) :
    k.tail = h.tail :=
  historySemantics_preserves_tail p h k step

/-- H. Every finite amount of growth occurs under dup star. -/
example (h : History schema.Packet) (n : Nat) :
    ∃ k, (denote (.star .dup : Program schema)).holds h k ∧
      k.head = h.head ∧ k.tail.length = h.tail.length + n :=
  dup_star_grows h n

-- The eleven idempotent semiring equations of Figure 2 apply even to
-- programs containing duplication. The proof uses the relation instances.
example (p q r : Program schema) :
    denote (.union p (.union q r)) = denote (.union (.union p q) r) ∧
    denote (.union p q) = denote (.union q p) ∧
    denote (.union p .drop) = denote p ∧
    denote (.union p p) = denote p ∧
    denote (.seq p (.seq q r)) = denote (.seq (.seq p q) r) ∧
    denote (.seq .id p) = denote p ∧
    denote (.seq p .id) = denote p ∧
    denote (.seq p (.union q r)) = denote (.union (.seq p q) (.seq p r)) ∧
    denote (.seq (.union p q) r) = denote (.union (.seq p r) (.seq q r)) ∧
    denote (.seq .drop p) = denote .drop ∧
    denote (.seq p .drop) = denote .drop := by
  simp only [denote_union, denote_seq, denote_id, denote_drop]
  exact ⟨(add_assoc _ _ _).symm, add_comm _ _, add_zero _, add_idem _,
    (mul_assoc _ _ _).symm, one_mul _, mul_one _, mul_add _ _ _, add_mul _ _ _,
    zero_mul _, mul_zero _⟩

#print axioms historyEquivNonemptyList
#print axioms denote_embed_iff
#print axioms dup_field_test_comm
#print axioms dup_star_grows
#print axioms unroll_left
#print axioms unroll_right
#print axioms induction_left
#print axioms induction_right
#print axioms denote_embed_derives
#print axioms historySemantics_preserves_tail

end DyNetKAT.NetKAT.Full
