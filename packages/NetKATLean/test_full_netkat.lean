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

-- Two different snapshots appear most recent first in the output history.
example (x : schema.Packet) (f : schema.Field) (v : schema.Value f)
    (tail : List schema.Packet) :
    (denote (.seq .dup (.seq (.assign1 f v) .dup))).holds ⟨x, tail⟩
      ⟨schema.model.update f v x, schema.model.update f v x :: x :: tail⟩ := by
  exact (Emits.seq (.dup x) (.seq (.assign f v x) (.dup _))).sound tail

-- Equal final packets do not make a recorded snapshot disappear.
example (x : schema.Packet) : denote (.dup : Program schema) ≠ denote .id := by
  intro eq
  have trace := ((denote_eq_iff_emits _ _).mp eq x [x] x).mp (.dup x)
  cases trace

-- The trace contract covers all finite numbers of duplications.
example (x : schema.Packet) (n : Nat) :
    Emits (.star .dup) x (List.replicate n x) x := by
  induction n with
  | zero => exact .starZero .dup x
  | succ n ih => simpa [List.replicate_succ'] using Emits.starStep ih (.dup x)

#print axioms denote_iff_emits
#print axioms denote_eq_iff_emits

private abbrev tiny := PacketSchema.ofFields Unit (fun _ => Fin 2)
private abbrev Tiny := Program tiny

private def writeBit (v : Fin 2) : Tiny := .assign1 () v
private def dupStar : Tiny := .star .dup

private def boundedDup : Nat → Tiny
  | 0 => .id
  | n + 1 => .union .id (.seq .dup (boundedDup n))

-- Tests and writes are silent, and test failure suppresses a later snapshot.
#guard check (.seq (fieldTest () (0 : Fin 2)) .dup : Tiny)
  (.seq .dup (fieldTest () (0 : Fin 2)))
#guard check (.seq (.seq (writeBit 1) (fieldTest () (0 : Fin 2))) .dup) .drop

-- The final packet is observed even if both programs record the same snapshot.
#guard !check (.seq .dup (writeBit 0)) (.seq .dup (writeBit 1))
-- Identical final packets can have different snapshots and histories.
#guard !check (.seq (.seq (writeBit 0) .dup) (writeBit 1))
  (.seq (.seq (writeBit 1) .dup) (writeBit 1))
#guard !check (.seq (.seq (writeBit 0) .dup) (.seq (writeBit 1) .dup))
  (.seq (.seq (writeBit 1) .dup) (.seq (.seq (writeBit 0) .dup) (writeBit 1)))

-- True unbounded equivalences, including a nullable loop body.
#guard check dupStar (.union .id (.seq .dup dupStar))
#guard check (.star (.union .id .dup) : Tiny) dupStar
#guard check (.seq dupStar dupStar) dupStar
-- These approximants agree with dupStar for all words of length at most 32.
#guard !check dupStar (boundedDup 32)
#guard !check (boundedDup 32) dupStar

#print axioms check_correct

private abbrev SymTiny := SPPProgram 1 2
private def setBit (v : Fin 2) : SPP.Policy 1 2 := .assign1 (0 : Fin 1) v
private def atBit (v : Fin 2) : SPP.Policy 1 2 := .fieldTestFor (0 : Fin 1) v

-- Exercise both engines independently on embedded policies.
#eval do
  let input : FieldDD.Pkt 1 2 := fun _ => 0
  let guarded := (atBit 0).seq (setBit 1)
  let cases : List (SPP.Policy 1 2 × SPP.Policy 1 2 × Bool) :=
    [(guarded.star, .union .id guarded, true),
     (.seq (.completeTest input) (setBit 1), guarded, true),
     (.seq (setBit 0) (setBit 1), setBit 1, true),
     (guarded, setBit 1, false),
     (.star (.star guarded), guarded, false)]
  for (p,q,expected) in cases do
    unless SPP.check p q == expected &&
        symbolicCheck (embed p) (embed q) == expected &&
        regionCheck (embed p) (embed q) == expected &&
        check (embed p) (embed q) == expected do
      throw (IO.userError "symbolic Full, reference Full, and SPP verdicts disagree")
  IO.println "The full checkers agree with SPP on embedded dup-free policies"

#eval do
  let capture0 : SymTiny := .seq (.seq (embed (setBit 0)) .dup) (embed (setBit 1))
  let capture1 : SymTiny := .seq (embed (setBit 1)) .dup
  let star : SymTiny := .star .dup
  let cases : List (SymTiny × SymTiny × Bool) :=
    [(capture0, capture1, false),
     (.seq (embed (atBit 0)) .dup, .seq .dup (embed (atBit 0)), true),
     (.seq (embed ((setBit 1).seq (atBit 0))) .dup, .drop, true),
     (star, .union .id (.seq .dup star), true),
     (.star (.union .dup .id), star, true),
     (.seq star star, star, true),
     (star, .union .id (.seq .dup (.union .id (.seq .dup .dup))), false)]
  for (p,q,expected) in cases do
    unless symbolicCheck p q == expected && regionCheck p q == expected && check p q == expected do
      throw (IO.userError "symbolic and reference history verdicts disagree")
  IO.println "The full checkers agree on snapshots and unbounded star"

#guard symbolicCheck (.dup : SPPProgram 1 0) .drop
#guard !symbolicCheck (.dup : SPPProgram 0 2) .id
#print axioms symbolicCheck_eq_check
#print axioms symbolicCheck_embed
#print axioms regionCheck_eq_check

-- Merging snapshots across distinct inputs would incorrectly equate these.
private def recordBit (flip : Bool) : SymTiny :=
  .union (.seq (embed (atBit 0)) (.seq (embed (setBit (if flip then 1 else 0))) .dup))
    (.seq (embed (atBit 1)) (.seq (embed (setBit (if flip then 0 else 1))) .dup))

#guard !regionCheck (recordBit false) (recordBit true)

-- An overlapping snapshot must reach the union of both continuations.
#guard regionCheck
  (.seq .dup (.union (embed (setBit 0)) (embed (setBit 1))))
  (.union (.seq .dup (embed (setBit 0))) (.seq .dup (embed (setBit 1))))

-- The single-SPP path handles a silent star before the only snapshot.
private def silentBody : SPP.Policy 1 2 := .seq (atBit 0) (setBit 1)

#guard (terminalSnapshotCheck
  (.seq (embed (.star silentBody)) .dup)
  (.seq (embed (.union .id silentBody)) .dup)).isSome
#guard regionCheck
  (.seq (embed (.star silentBody)) .dup)
  (.seq (embed (.union .id silentBody)) .dup)
#guard !(terminalSnapshotCheck (.seq .dup .dup : SymTiny) .dup).isSome

-- A guarded star can leave its ingress value, while carrying the other
-- field from the original input into every reachable snapshot.
private def guardedChain (suffix : SPP.Policy 2 3) : SPPProgram 2 3 :=
  let ingress : SPP.Policy 2 3 := .fieldTestFor (0 : Fin 2) (0 : Fin 3)
  .seq (embed (.seq ingress suffix)) .dup

#eval show IO Unit from do
  let write (v : Fin 3) : SPP.Policy 2 3 := .assign1 (0 : Fin 2) v
  let hop (u v : Fin 3) : SPP.Policy 2 3 := .seq (.fieldTestFor (0 : Fin 2) u) (write v)
  let chain := guardedChain (.star (.union (hop 0 1) (hop 1 2)))
  let expected := guardedChain (.union .id (.union (write 1) (write 2)))
  let missing := guardedChain (.union .id (write 1))
  let losesInput := guardedChain
    (.seq (.union .id (.union (write 1) (write 2))) (.assign1 (1 : Fin 2) (0 : Fin 3)))
  unless regionCheck chain expected && check chain expected &&
      !regionCheck chain missing && !check chain missing &&
      !regionCheck chain losesInput && !check chain losesInput do
    throw (IO.userError "guarded star lost reachability or input correlation")
  -- The additional snapshot forces region search. The silent loop
  -- reaches the same control with new packet fragments in successive rounds.
  let chainTwice := Program.seq chain .dup
  let expectedTwice := Program.seq expected .dup
  let missingTwice := Program.seq missing .dup
  unless regionCheck chainTwice expectedTwice && check chainTwice expectedTwice &&
      !regionCheck chainTwice missingTwice && !check chainTwice missingTwice do
    throw (IO.userError "silent frontier lost a fragment at a revisited control")

-- The silent cycle can change the final packet before any snapshot.
#guard !regionCheck (.star (.seq (embed silentBody) .dup)) (embed (.star silentBody))

-- The initial final-packet relations are empty. The mismatch is reachable
-- only after consuming a snapshot, and must still be detected.
#guard !regionCheck (.seq .dup (embed (setBit 0))) (.seq .dup (embed (setBit 1)))

-- Matrix squaring is selected for a loop with no new structural pairs.
-- The chain would add a non-identity pair on its first square.
#guard prefersSilentSquaring (control (.star (embed (setBit 1)) : SymTiny))
#guard !prefersSilentSquaring
  (control (.seq (embed (atBit 0)) (.seq (embed (setBit 1)) .dup) : SymTiny))
#guard regionCheck
  (.star (embed (setBit 1)))
  (.union .id (embed (setBit 1)))

#guard regionCheck (.dup : SPPProgram 1 0) .drop
#guard !regionCheck (.dup : SPPProgram 0 0) .id

end DyNetKAT.NetKAT.Full
