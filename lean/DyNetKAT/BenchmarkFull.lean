import NetKATLean.Full

open DyNetKAT.NetKAT DyNetKAT.NetKAT.Full

private def parsePolicy (fields values : Nat) (line : String) :
    Except String (SPPProgram fields values) := do
  let mut stack : List (SPPProgram fields values) := []
  for token in line.splitOn " " do
    stack ← match token, stack with
      | "zero", _ => pure (.drop :: stack)
      | "one", _ => pure (.id :: stack)
      | "dup", _ => pure (.dup :: stack)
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
            let term : SPPProgram fields values ← match op with
              | "test" => pure (Full.fieldTest field value)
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
  let [engine, path, count] := args |
    throw (IO.userError "usage: netkat-full-bench ENGINE INPUT COUNT")
  unless engine == "reference" || engine == "symbolic" || engine == "regions" do
    throw (IO.userError s!"Unknown engine: {engine}")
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
    let start ← IO.monoNanosNow
    -- Force the pure checker before reading the end timestamp.
    result.set (if engine == "regions" then regionCheck p q
      else if engine == "symbolic" then symbolicCheck p q else check p q)
    let stop ← IO.monoNanosNow
    let verdict ← result.get
    stdout.putStrLn s!"{verdict},{start - parseStart},{stop - start}"
    stdout.flush
