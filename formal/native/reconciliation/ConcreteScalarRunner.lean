import ConcreteScalarRows

/- Executable check, separate from kernel replay.  Consume the same two
   little-endian buffers as the native driver. -/
open NiuePay.ConcreteScalar

def frameAt (raw : ByteArray) (stride row : Nat) : Frame := Id.run do
  let mut a := #[]
  for i in [0:stride] do
    let mut v := 0
    for j in [0:8] do
      v := v + (raw[(row*stride+i)*8+j]!.toNat <<< (j*8))
    a := a.push v
  return a

def main : IO Unit := do
  let inputs ← IO.FS.readBinFile "inputs.bin"
  let outputs ← IO.FS.readBinFile "outputs.bin"
  let n := table.size * 192
  unless inputs.size == n*44*8 && outputs.size == n*34*8 do
    throw (IO.userError "bad frame count")
  for i in [0:n] do
    let r := frameAt inputs 44 i
    let expected := some (frameAt outputs 34 i)
    unless word r 0 == i/192 do throw (IO.userError "wrong target order")
    let some p := table[i/192]? | throw (IO.userError "no row")
    let source := sourceOutcome p r
    let target := targetOutcome p r
    unless expected == source && target == source do
      throw (IO.userError s!"target {i/192} case {i%192} {repr expected} {repr source} {repr target}")
  IO.println s!"{n} states matched"
