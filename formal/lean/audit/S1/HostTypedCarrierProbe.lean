import HostTypedCarrierPacket

/-! Count every binder in every public and internal question on
    the original program. Keep impossible declarations as refusals. -/
open Makoto.S1 Schema Raw.Full.Goal Carriers
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
open Ukehi Discharged
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def controls (p : Schema.Program) : IO Unit := do
  let seq : Var := ⟨0,.Seq (.Int .U8),.result⟩
  let sl : Var := ⟨0,.Slice (.Int .U8),.result⟩
  let absent := {seq with ty := .Struct p.types.length}
  unless accepted p 1 [seq,sl] && seq.name != sl.name do fail "sequence carrier"
  let .node .list [] := valuation p 1 seq.name | fail "sequence default"
  if accepted p 0 [seq] || accepted p 64 [seq,absent] || accepted p 64 [absent,sl] ||
      accepted p 1 [{sl with ty := .Box .Bool}] then fail "invalid context"

private def scan (p : Schema.Program) (packet : Packet) : IO (Nat × Nat × Nat) := do
  let mut total := 0
  let mut copies := 0
  let mut affected := 0
  for c in rows packet do
    let mut found := false
    for v in variables c do
      total := total+1
      unless (zero p 64 (SpecQuestions.binder v).ty).isSome do fail "uninhabited"
      match v.ty with
      | .Seq _ =>
        unless p.package == "ledger" && (zero p 64 v.ty).isNone do fail "unexpected sequence"
        copies := copies+1
        found := true
      | _ => unless (zero p 64 v.ty).isSome do fail "unexpected carrier"
    if found then affected := affected+1
  IO.println s!"{p.package} {total} binders, {copies} sequence binders in {affected} claims"
  (← IO.getStdout).flush
  return (total,copies,affected)

def main (args : List String) : IO Unit := do
  let [root] := args | fail "inputs"
  let mut publicCount := 0
  let mut localCount := 0
  let mut binders := 0
  let mut sequences := 0
  let mut claims := 0
  for name in ["ledger","codec","crypto","divrem","echo","files","fill","gate","mask",
      "octet","pair","search","tls","transfer","workspace"] do
    let bs := (← IO.FS.readBinFile (System.FilePath.mk root / (name ++ ".json"))).data.toList
    let some (p,t) := Carriers.check bs 64 | fail name
    unless p.package == name do fail "wrong package"
    controls p
    let (n,k,m) ← scan p t
    publicCount := publicCount+(published t).length
    localCount := localCount+(extra t).length
    binders := binders+n
    sequences := sequences+k
    claims := claims+m
  unless publicCount == 847 && localCount == 5 && binders == 12272 && sequences == 23 do
    fail "changed coverage"
  IO.println s!"{binders} binders across {publicCount} public and {localCount} internal claims."
  IO.println s!"{sequences} sequence binders in {claims} claims. Rejected 60 controls."
