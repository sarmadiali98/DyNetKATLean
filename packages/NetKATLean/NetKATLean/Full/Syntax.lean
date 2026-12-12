import NetKATLean.Core.AST

namespace DyNetKAT.NetKAT.Full

/-- Full NetKAT programs over the shared packet schema and predicate language. -/
inductive Program (schema : PacketSchema := ctxSchema)
  | drop
  | id
  | test (predicate : Predicate schema)
  | completeTest (packet : schema.Packet)
  | assign1 (field : schema.Field) (value : schema.Value field)
  | union (p q : Program schema)
  | seq (p q : Program schema)
  | star (p : Program schema)
  | dup

end DyNetKAT.NetKAT.Full
