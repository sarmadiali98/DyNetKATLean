import NetKATLean.Full.Algebra
import NetKATLean.Full.Symbolic

namespace DyNetKAT.NetKAT.Full

open KATLean

variable {d n : Nat}

/-- Recognize syntax that already belongs to the dup-free fragment. -/
private def silentPolicy? : (p : SPPProgram d n) → Option {q : SPP.Policy d n // embed q = p}
  | .drop => some ⟨.drop,rfl⟩
  | .id => some ⟨.id,rfl⟩
  | .test a => some ⟨.test a,rfl⟩
  | .completeTest x => some ⟨.completeTest x,rfl⟩
  | .assign1 f v => some ⟨.assign1 f v,rfl⟩
  | .dup => none
  | .union p q => do
    let a ← silentPolicy? p
    let b ← silentPolicy? q
    return ⟨.union a.val b.val, by simp [embed,a.property,b.property]⟩
  | .seq p q => do
    let a ← silentPolicy? p
    let b ← silentPolicy? q
    return ⟨.seq a.val b.val, by simp [embed,a.property,b.property]⟩
  | .star p => do
    let a ← silentPolicy? p
    return ⟨.star a.val, by simp [embed,a.property]⟩

/-- Factor a common final duplication across silent prefixes and choice. -/
private def terminalPolicy? : (p : SPPProgram d n) →
    Option {q : SPP.Policy d n // denote p = denote (.seq (embed q) .dup)}
  | .dup => some ⟨.id,by simp [embed]⟩
  | .seq p q => do
    let a ← silentPolicy? p
    let b ← terminalPolicy? q
    return ⟨.seq a.val b.val, by
      calc
        denote (.seq p q) = denote (embed a.val) * denote (.seq (embed b.val) .dup) :=
          (denote_seq p q).trans (congrArg₂ (· * ·) (congrArg denote a.property.symm) b.property)
        _ = _ := by simp only [embed, denote_seq, mul_assoc]⟩
  | .union p q => do
    let a ← terminalPolicy? p
    let b ← terminalPolicy? q
    return ⟨.union a.val b.val, by
      calc
        denote (.union p q) = denote (.seq (embed a.val) .dup) + denote (.seq (embed b.val) .dup) :=
          (denote_union p q).trans (congrArg₂ (· + ·) a.property b.property)
        _ = _ := by simp only [embed, denote_seq, denote_union, add_mul]⟩
  | _ => none

private theorem terminal_holds (p : SPP.Policy d n) (h k : History (FieldDD.Pkt d n)) :
    (denote (.seq (embed p) .dup)).holds h k ↔
      Semantics p h.head k.head ∧ k.tail = k.head :: h.tail := by
  change (∃ mid, (denote (embed p)).holds h mid ∧ (denote .dup).holds mid k) ↔ _
  cases h with
  | mk x tail =>
    constructor
    · rintro ⟨⟨y,t⟩,hm,hk⟩
      obtain ⟨rfl,packet⟩ := ((historySemantics_iff_packetSemantics p x y tail t).mp
        ((denote_embed_iff ..).mp hm))
      rw [(denote_dup ..).mp hk]
      exact ⟨packet,rfl⟩
    · intro h
      refine ⟨⟨k.head,tail⟩,(denote_embed_iff ..).mpr
        ((historySemantics_iff_packetSemantics ..).mpr ⟨rfl,h.1⟩),?_⟩
      apply (denote_dup ..).mpr
      cases k with
      | mk y t =>
        have ht : t = y :: tail := h.2
        subst t
        rfl

private theorem terminal_eq (p q : SPP.Policy d n) :
    denote (.seq (embed p) .dup) = denote (.seq (embed q) .dup) ↔
      ∀ x y, Semantics p x y ↔ Semantics q x y := by
  constructor
  · intro h x y
    have eq := congrArg (fun r : Rel _ => r.holds ⟨x,[]⟩ ⟨y,[y]⟩) h
    simpa only [terminal_holds, and_true] using Iff.of_eq eq
  · intro h
    apply Rel.ext_holds
    intro x y
    rw [terminal_holds, terminal_holds, h]

-- A trailing equality test restricts the packets that enter the star.
private def guardedIngress : SPP.Policy d n → Bool
  | .test (.pFieldEq _) | .completeTest _ => true
  | .seq _ q => guardedIngress q
  | _ => false

-- Use the certified prefix-first closure for guarded stars. The diagrams
-- retain the relation from each original input to its reachable packets.
private def compileBlock : (p : SPP.Policy d n) → SPP.M n (SPP.Cert (Semantics p))
  | .seq p (.star q) => do
    let a ← compileBlock p
    let b ← compileBlock q
    if guardedIngress p then
      SPP.seqStar p q a b
    else
      let loop ← SPP.star q b
      let c ← SPP.times d a.val loop.val
      return ⟨c.val,by rw [c.property,a.property,loop.property]; rfl⟩
  | .seq p q => do
    let a ← compileBlock p
    let b ← compileBlock q
    let c ← SPP.times d a.val b.val
    return ⟨c.val,by rw [c.property,a.property,b.property]; rfl⟩
  | .union p q => do
    let a ← compileBlock p
    let b ← compileBlock q
    let c ← SPP.plus d a.val b.val
    return ⟨c.val,by rw [c.property,a.property,b.property]; rfl⟩
  | .star p => do SPP.star p (← compileBlock p)
  | p => SPP.compile p

/-- Compare two policies that have a silent block followed by a single
terminal snapshot. A successful recognition carries the reference verdict. -/
def terminalSnapshotCheck (p q : SPPProgram d n) : Option {b : Bool // b = check p q} := do
  let a ← terminalPolicy? p
  let b ← terminalPolicy? q
  let left := (compileBlock a.val {}).1
  let right := (compileBlock b.val {}).1
  return ⟨SPP.same d left.val right.val, by
    apply Bool.eq_iff_iff.mpr
    have eq : denote p = denote q ↔
        denote (.seq (embed a.val) .dup) = denote (.seq (embed b.val) .dup) :=
      ⟨fun h => a.property.symm.trans (h.trans b.property),
        fun h => a.property.trans (h.trans b.property.symm)⟩
    rw [SPP.same_iff, left.property, right.property, check_correct, eq, terminal_eq]
    constructor
    · intro h x y; exact Iff.of_eq (congrFun (congrFun h x) y)
    · intro h; funext x y; exact propext (h x y)⟩

end DyNetKAT.NetKAT.Full
