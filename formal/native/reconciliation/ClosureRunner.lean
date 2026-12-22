import ClosureEffects
open NiuePay.ConcreteRam NiuePay.ClosureStorage

def decode (fields : List String) : Option (List Access) := do
  let mut events := #[]
  let mut cells := fields
  for _ in [:fields.length / 3] do
    let op :: address :: byte :: rest := cells | none
    let p ← address.toNat?
    let v ← byte.toNat?
    guard (p < 2^64 && v < 256 && toString p == address && toString v == byte)
    let a := BitVec.ofNat 64 p
    let b := BitVec.ofNat 8 v
    let event ← match op with
      | "W" => some (Access.write a b)
      | "R" => some (Access.read a b)
      | _ => none
    events := events.push event
    cells := rest
  guard cells.isEmpty
  return events.toList

def initialHeap (text : String) : Option Heap := do
  let mut xs : Heap := []
  let mut last := 0
  let mut size := 0
  for line in text.splitOn "\n" do
    if line != "" then
      let [address,byte] := line.splitOn " " | none
      let [.write a v] ← decode ["W",address,byte] | none
      guard (last ≤ a.toNat && v != 0)
      last := a.toNat + 1
      xs := store 0 a v xs
      size := size+1
  guard (size == 2406)
  return xs

def checkRows (initial : Heap) (text : String) : Option Nat := do
  let mut xs := initial
  let mut size := 0
  let mut i := 0
  let mut carried := 0
  for line in text.splitOn "\n" do
    if line != "" then
      let index :: count :: rest := line.splitOn " " | none
      guard (index == toString i)
      let t ← decode rest
      guard (count == toString t.length)
      if i < 5146 || i % 2 == 0 then xs := initial
      else
        guard (run initial t).isNone
        carried := carried + 1
      xs ← run xs t
      size := size + t.length
      i := i + 1
  guard (i == 5828 && carried == 341 && size == 27818)
  return size

def main (args : List String) : IO Unit := do
  let path :: logs := args | throw (IO.userError "supply image and logs")
  let some initial := initialHeap (← IO.FS.readFile path) | throw (IO.userError "image")
  for log in logs do
    let text ← IO.FS.readFile log
    match checkRows initial text with
    | some n => IO.println s!"accepted {n}"
    | none => IO.println "rejected"
