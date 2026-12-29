import ShaSlot
open Norito.Release.ShaSlot
deriving instance Repr for Change, Op
def main : IO Unit := do
  let raw : List Nat := @0@
  for (w,i) in raw.zipIdx do
    let some op := decodeOp i w | throw (IO.userError "unsupported compressor instruction")
    IO.println ((repr op).pretty 65536)
