import HostTypedSpans

/-! Check the call closure of every function with a mutable slice,
    including the TLS credential loader and the recursive visitor. -/
open Makoto.S1 Schema Raw.Full.Goal HostLive.StaticFlow LoanLengths
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (s : String) : IO α := throw (IO.userError s)

private def sliceInventory : List (String × List (Nat × Nat)) :=
  [("pair",[(5,0),(5,1)]),("workspace",[(6,0)]),("fill",[(9,0)]),
   ("ledger",[(8,0)]),("echo",[(6,0)]),("crypto",[(7,3)]),("tls",[(6,1)]),
   ("codec",[]),("divrem",[]),("files",[]),("gate",[]),("mask",[]),("octet",[]),
   ("search",[]),("transfer",[])]

def main (args : List String) : IO Unit := do
  let [root] := args | fail "inputs"
  let mut found := 0
  let mut checked := 0
  for (name,expected) in sliceInventory do
    let bs := (← IO.FS.readBinFile (System.FilePath.mk root / (name ++ ".json"))).data.toList
    let some p := Raw.decodeAll bs | fail name
    unless p.package == name && LoanLengths.scan p do fail "span scan"
    let mut seen := []
    for (f,i) in p.fns.zipIdx do
      if f.body.isSome && needed p f then
        for (d,k) in f.locals.zipIdx do
          if exclusive f k && Raw.Full.Static.sliced p d.ty then seen := (i,k)::seen
        if LoanLengths.scan {p with fns := p.fns.set i {f with body := some []}} then
          fail "missing return"
        let some g := p.fns[0]? | fail "first declaration"
        for op in [HeapOp.BoxTryNew,.VecTryReserve] do
          if LoanLengths.scan {p with fns := p.fns.set 0 {g with intrinsic := some (.Heap op)}} then
            fail "unsupported allocation"
        if name == "workspace" || name == "tls" then
          let some h := p.fns[5]? | fail "callee"
          if LoanLengths.scan {p with fns := p.fns.set 5 {h with body := none}} then
            fail "open call closure"
        checked := checked+1
    unless seen.reverse == expected do fail "slice slots"
    found := found+seen.length
    IO.println s!"{name} {seen.length} exclusive slices"
    (← IO.getStdout).flush
  unless checked == 7 && found == 8 do fail "coverage"
  IO.println "Checked 8 exclusive slices on 7 functions in 15 programs. Refused 23 edits."
