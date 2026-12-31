import DataFuelBatch

/-! Read all first replies in succession. Compare with an
    independent natural number computation and check a nonconstant
    suffix, including EOF before another completed byte. -/
open Makoto.S1 Raw Full Goal.Cert.Octet
set_option autoImplicit false

private def tape (i : Nat) : Calls.Oracle := fun j =>
  let v := (i+j) % 257
  if v = 256 then none else some (UInt8.ofNat v)

private def wanted (n : Nat) : Value :=
  number (if n % 257 = 256 then 77 else (n % 257 + 1) % 256) .U8

def main : IO Unit := do
  for n in [0,1,3,257] do
    let some (xs,tail) := batch n (tape 255) | throw (IO.userError "unexpected limit")
    unless xs == (List.range n).map (fun i => wanted (i+255)) do
      throw (IO.userError "output")
    for k in List.range 260 do
      unless tail k == tape 255 (n+k) do throw (IO.userError "suffix")
    if tail 0 == tape 255 (n+1) then throw (IO.userError "duplicated reply")
  IO.println "Four batches, 261 returned values and 1040 suffix positions matched."
