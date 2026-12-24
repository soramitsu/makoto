import SemanticsPaths

/- Trusted adapter for the little-endian table from semantics_ir.py.
   Every block in a body is retained, including predecessors without a
   syntactically reachable path from entry. Only the masks are big endian. -/
open NiuePay.SemanticsFlow
set_option autoImplicit false

abbrev Read := StateT Nat (Except String)

def byte (a : ByteArray) : Read Nat := do
  let i ← get
  set (i+1)
  if h : i < a.size then return a[i].toNat
  throw "unexpected end"

def word (a : ByteArray) : Read Nat := do
  let i ← get
  set (i+4)
  if h : i+3 < a.size then
    return a[i].toNat + 256 * (a[i+1].toNat + 256 * (a[i+2].toNat + 256 * a[i+3].toNat))
  throw "truncated word"

def flag (a : ByteArray) : Read Bool := do
  match ← byte a with
  | 0 => return false
  | 1 => return true
  | _ => throw "invalid flag"

def operation (symbols : Array Proc) (k : Nat) : Read Op := do
  if k == 0 then return .work
  if k == 1 then return .raise
  if k == 2 then return .catchFlag
  if k ≥ 131072 then return .reset (k-131072)
  if k ≥ 65536 then return .use (k-65536)
  if k < 4 then throw "reserved opcode"
  let some p := symbols[k-4]? | throw "unknown call"
  return .call p

def readBlock (symbols : Array Proc) (a : ByteArray) : Read Block := do
  let distance ← word a
  let kind ← byte a
  let width ← word a
  let edges ← word a
  let ops ← word a
  let mut mask := 0
  for _ in [:width] do
    mask := 256*mask + (← byte a)
  let mut targets := []
  for _ in [:edges] do
    targets := (← word a) :: targets
  let exit ← match kind,targets with
    | 0,[] => pure Exit.ret
    | 1,[] => pure Exit.trap
    | 2,[no,yes] => pure (Exit.test yes no)
    | 3,js => pure (Exit.jump js.reverse)
    | _,_ => throw "malformed terminator"
  let mut code := []
  for _ in [:ops] do
    code := (← operation symbols (← word a)) :: code
  return ⟨distance,mask,code.reverse,exit⟩

def replay (a : ByteArray) : Read String := do
  let n ← word a
  let mut symbols := #[]
  for _ in [:n] do
    let p : Proc := ⟨← word a,← word a,← flag a,← flag a,← flag a⟩
    if p.cleanup && (p.risk || p.cells != 0) then throw "invalid cleanup"
    symbols := symbols.push p
  let mut functions := 0
  let mut blocks := 0
  let mut ops := 0
  let mut cells := 0
  let mut maximum := 0
  for i in [:symbols.size] do
    let p := symbols[i]!
    let size ← word a
    if size == 0 then
      if p.rank != 0 || p.cells != 0 || p.risk then throw "invalid leaf"
    else
      let mut body := #[]
      for _ in [:size] do
        let b ← readBlock symbols a
        ops := ops + b.ops.length
        maximum := max maximum b.distance
        body := body.push b
      if !validate p body then throw s!"unproved function {i}"
      functions := functions + 1
      cells := cells + p.cells
      blocks := blocks + size
  if (← get) != a.size then throw "trailing data"
  return s!"{n} {functions} {blocks} {ops} {cells} {maximum}"

def main (args : List String) : IO Unit := do
  let [name] := args | throw (IO.userError "expected one input")
  let data ← IO.FS.readBinFile name
  match replay data 0 with
  | .ok (s,_) => IO.println s
  | .error msg => throw (IO.userError msg)
