import NetKATLean.Core.SPP

open DyNetKAT.NetKAT

private abbrev schema (fields values : Nat) :=
  PacketSchema.ofFields (Fin fields) (fun _ => Fin values)

private def parsePolicy (fields values : Nat) (line : String) :
    Except String (NetKAT (schema fields values)) := do
  let mut stack : List (NetKAT (schema fields values)) := []
  for token in line.splitOn " " do
    stack ← match token, stack with
      | "zero", _ => pure (.drop :: stack)
      | "one", _ => pure (.id :: stack)
      | "star", p :: rest => pure (.star p :: rest)
      | "seq", q :: p :: rest => pure (.seq p q :: rest)
      | "union", q :: p :: rest => pure (.union p q :: rest)
      | _, _ => do
        let [op, field, value] := token.splitOn ":"
          | throw s!"Invalid token or stack: {token}"
        let some f := field.toNat? | throw s!"Invalid field: {field}"
        let some v := value.toNat? | throw s!"Invalid value: {value}"
        if hf : f < fields then
          if hv : v < values then
            let field : Fin fields := ⟨f, hf⟩
            let value : Fin values := ⟨v, hv⟩
            let term : NetKAT (schema fields values) ← match op with
              | "test" => pure (.fieldTestFor field value)
              | "not" => pure (.test (.pNot (.pFieldEq ⟨field, value⟩)))
              | "set" => pure (.assign1 field value)
              | _ => throw s!"Invalid atom: {op}"
            pure (term :: stack)
          else throw s!"Value out of domain: {v}"
        else throw s!"Field out of domain: {f}"
  let [policy] := stack | throw "Expected one policy"
  return policy

private def readNat (value : String) : IO Nat :=
  match value.toNat? with
  | some n => pure n
  | none => throw (IO.userError s!"Invalid number: {value}")

def main (args : List String) : IO Unit := do
  let (path, count, mode) ← match args with
    | [path, count] => pure (path, count, "")
    | [path, count, mode] =>
      if ["--forward", "--backward", "--direction"].contains mode then
        pure (path, count, mode)
      else throw (IO.userError s!"Unknown mode: {mode}")
    | _ => throw (IO.userError "usage: netkat-spp-bench INPUT COUNT [--forward|--backward|--direction]")
  let count ← readNat count
  let [fieldText, valueText, left, right] := (← IO.FS.readFile path).trim.splitOn "\n"
    | throw (IO.userError "Expected four input lines")
  let fields ← readNat fieldText
  let values ← readNat valueText
  let stdout ← IO.getStdout
  let result ← IO.mkRef false
  for _ in [:count] do
    let parseStart ← IO.monoNanosNow
    let p ← IO.ofExcept (parsePolicy fields values left)
    let q ← IO.ofExcept (parsePolicy fields values right)
    if mode == "--direction" then
      stdout.putStrLn (if SPP.preferBackward (d := fields) (n := values) p q then "backward" else "forward")
      continue
    let start ← IO.monoNanosNow
    let verdict :=
      if mode == "--forward" then SPP.checkWithDirection (d := fields) (n := values) false p q
      else if mode == "--backward" then SPP.checkWithDirection (d := fields) (n := values) true p q
      else SPP.check (d := fields) (n := values) p q
    -- The IO write forces the pure checker before the compiler can read
    -- the stop clock. Read the verdict back outside the timed interval.
    result.set verdict
    let stop ← IO.monoNanosNow
    let verdict ← result.get
    stdout.putStrLn s!"{verdict},{start - parseStart},{stop - start}"
    stdout.flush
