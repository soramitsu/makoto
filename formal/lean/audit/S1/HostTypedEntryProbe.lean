import HostTypedEntryPair

/-! Check the original guard order against empty, short and long
    buffers, plus successful and failing boundary bytes. -/
open Makoto.S1 Raw.Full Raw.Full.Goal WindowsMeaning.Exposed.PairInput
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (why : String) : IO α :=
  throw (IO.userError ("Pair input " ++ why))

private def bytes (n : Nat) (x : Int) : List Image :=
  (List.replicate n (.int 37)).set 0 (.int x)

def main (args : List String) : IO Unit := do
  let [inputs] := args | fail "inputs"
  let bs := (← IO.FS.readBinFile (System.FilePath.mk inputs / "pair.json")).data.toList
  let some p := Raw.decodeAll bs | fail "decode"
  let some f := p.fns[5]? | fail "missing function"
  let [l,h] := f.requires | fail "two clauses"
  unless p.package == "pair" && f.body.isSome && scan [l,h] do fail "guard order"
  for cs in [[h,l],[l,l],[h,h],[h],[l],[],[l,h,h]] do
    if scan cs then fail "edited guards"
  let mut size := 0
  let mut head := 0
  let mut yes := 0
  for m in [:7] do
    for n in [:6] do
      for x in [0,255] do
        for y in [0,255] do
          let left := bytes m x
          let right := bytes n y
          match verdictAt left right with
          | some 0 =>
            if m == 4 && n == 3 then fail "unexpected length failure"
            size := size+1
          | some 1 =>
            if m != 4 || n != 3 || (x == 0 && y == 0) then fail "unexpected byte failure"
            head := head+1
          | none =>
            unless m == 4 && n == 3 && x == 0 && y == 0 do fail "unexpected success"
            yes := yes+1
          | _ => fail "bad index"
  unless size == 164 && head == 3 && yes == 1 do fail "coverage"
  for bad in [Image.unit,Image.bool false,Image.node (.int 0) [.int 1]] do
    if startsZero [bad] then fail "invalid byte"
  IO.println "Pair rejected 164 sizes and 3 first bytes, accepted 1 pair, and refused 7 clause edits and 3 malformed values."
