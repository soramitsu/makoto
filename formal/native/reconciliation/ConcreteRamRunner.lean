import ConcreteRamRows

open NiuePay.ConcreteRam

def showAccess : Access → String
  | .read a b => s!" R {a.toNat} {b.toNat}"
  | .write a b => s!" W {a.toNat} {b.toNat}"

def materialize : IO ByteArray := do
  let mut index := 0
  let mut size := 0
  let mut lines := #[]
  for row in recorded do
    let events := row.val.flatMap encodedSpan
    unless events == recordedEvents row.val && (replay empty events).isSome do
      throw (IO.userError s!"invalid RAM replay at {index}")
    size := size + events.length
    let text := String.join (events.map showAccess)
    lines := lines.push s!"{index} {events.length}{text}\n"
    index := index+1
  unless index == 4180 && size == 8666 do
    throw (IO.userError "incomplete RAM table")
  return (String.join lines.toList).toUTF8

def boundary : IO Unit := do
  let initial : Memory := fun p => BitVec.ofNat 8 (p.toNat + 7)
  let a : Address := 0xfffffffffffffffe
  let (finalState, stores) := writeLoop initial a 4 0x12345678
  let (result, loads) := readLoop finalState a 4 0
  let writes := [wrapping a 0x78, wrapping (a+1) 0x56, wrapping 0 0x34, wrapping 1 0x12]
  let reads := [Access.read 1 0x12, .read 0 0x34, .read (a+1) 0x56, .read a 0x78]
  unless stores == writes && loads == reads && result == 0x12345678 &&
      (fastLoop finalState a 4 0).toNat == result && finalState 2 == initial 2 &&
      (replay initial (writes ++ reads)).isSome &&
      (replay initial (writes ++ [.read 0 0x35])).isNone do
    throw (IO.userError "bad wrap or read-after-write")
where wrapping (p : Address) (v : NiuePay.ConcreteRam.Byte) := Access.write p v

def main (files : List String) : IO Unit := do
  boundary
  let expected ← materialize
  for file in files do
    let bytes ← IO.FS.readBinFile file
    IO.println (if bytes == expected then "accepted" else "rejected")
