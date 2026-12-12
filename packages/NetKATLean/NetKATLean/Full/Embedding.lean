import NetKATLean.Full.Semantics

namespace DyNetKAT.NetKAT.Full

variable {schema : PacketSchema}

/-- Include every constructor of the original dup-free language. -/
def embed : NetKAT schema → Program schema
  | .drop => .drop
  | .id => .id
  | .test a => .test a
  | .completeTest packet => .completeTest packet
  | .assign1 f v => .assign1 f v
  | .union p q => .union (embed p) (embed q)
  | .seq p q => .seq (embed p) (embed q)
  | .star p => .star (embed p)

/-- Preservation and reflection of the original history semantics. -/
theorem denote_embed_iff (p : NetKAT schema) (h k : History schema.Packet) :
    (denote (embed p)).holds h k ↔ HistorySemantics p h k := by
  induction p generalizing h k with
  | drop => rfl
  | id => rfl
  | test a => exact and_comm
  | completeTest packet => exact and_comm
  | assign1 f v => rfl
  | union p q ihp ihq =>
    exact or_congr (ihp h k) (ihq h k)
  | seq p q ihp ihq =>
    exact exists_congr fun mid => and_congr (ihp h mid) (ihq mid k)
  | star p ih =>
    exact ⟨Relation.ReflTransGen.mono (fun x y => (ih x y).mp),
      Relation.ReflTransGen.mono (fun x y => (ih x y).mpr)⟩

end DyNetKAT.NetKAT.Full
