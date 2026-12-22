import LoanCaller

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
open Lengths.SourceValues (Octet ValidPair)
open MakotoPkg.m_main (T_Pair)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

open Sequence.Certificates.Link.Combined

def rowTest (t : Index) (i : Nat) (r : Rule) : IO Unit := do
  let x := t.stream
  unless Charge r x t.plan i do throw (IO.userError "rejected original caller")
  let text := Print.render r
  unless text == (generated r).statement do throw (IO.userError "source printer changed")
  let change := fun s => {x with input := {x.input with statements := (x.input.statements.modify i (fun a => (a.1,s)))}}
  let edits := [text ++ " ",text.replace "x0_n" "fresh",text.replace "(255 : Int)" "(254 : Int)"]
  for next in edits do
    if next == text then throw (IO.userError "ineffective statement edit")
    if Charge r (change next) t.plan i then throw (IO.userError "accepted changed formula")
  let some raw := x.input.evidence[i]? | throw (IO.userError "missing evidence")
  let some c := EvidenceRead.read raw | throw (IO.userError "bad evidence")
  let zero := {c with weights := c.weights.map fun ws => ws.map fun _ => 0}
  let some wrong := EvidenceWire.canonical zero | throw (IO.userError "cannot write zero certificate")
  let some reread := EvidenceRead.read wrong | throw (IO.userError "malformed zero certificate")
  if (ShortWire.verify 8192 (sent r) reread.weights).isSome then
    throw (IO.userError "accepted all-zero weights")
  let edited := {x with input := {x.input with evidence := x.input.evidence.set i wrong}}
  if Charge r edited t.plan i then throw (IO.userError "accepted changed weights")
  let other := if i = 16 then 19 else 16
  let alternate := x.input.evidence[other]?.getD []
  let swapped := {x with input := {x.input with evidence := x.input.evidence.set i alternate}}
  if Charge r swapped t.plan i then throw (IO.userError "accepted swapped weights")

def alterAdd (s : Schema.Stmt) : Schema.Stmt := match s.kind with
  | .While pre g inv rank body cfg =>
    let body' := body.modify 2 fun k =>
      {k with kind := .Let 6 (.Binary .Add (.Copy 3) (.Const (.Int "2" .U16)))}
    {s with kind := .While pre g inv rank body' cfg}
  | _ => s

def releaseTest (label : String) (t other : Index) (b : Bool) : IO Unit := do
  let some _ := read label t.stream | throw (IO.userError "rejected original stream")
  let some core := CoreVC.Native.Verify.parse 256 t.stream.input.core |
    throw (IO.userError "missing tree")
  let some p := Schema.decode core | throw (IO.userError "undecodable Core")
  unless origin p == some b do throw (IO.userError "wrong control form")
  let moved := Recognize.edit p 9 fun f =>
    {f with body := f.body.map fun block => block.modify 0 fun s => {s with site := 22}}
  let rename := Recognize.edit p 9 fun f =>
    {f with locals := f.locals.modify 0 fun d => {d with origin := .Source "fresh" 0}}
  let badAdd := Recognize.edit p 9 fun f =>
    {f with body := f.body.map fun block => block.modify 3 alterAdd}
  let later := Recognize.edit p 9 fun f =>
    {f with body := f.body.map fun block => block.modify 5 fun s => {s with site := 47}}
  unless origin later == some b do throw (IO.userError "return site was fixed")
  for prior in [moved,rename] do
    if (LoopCheck.verify prior).isNone then throw (IO.userError "unexpected baseline rejection")
  for changed in [moved,rename,badAdd] do
    if (origin changed).isSome then throw (IO.userError "accepted changed Core")
  for (r,i) in (rules b).zipIdx 16 do
    rowTest t i r
    if i == 17 || i == 18 then
      let x := t.stream
      let some old := x.input.statements[i]? | throw (IO.userError "missing statement")
      let some next := other.stream.input.statements[i]? | throw (IO.userError "missing peer")
      if old.1 != next.1 || old.2 == next.2 then throw (IO.userError "site collision changed")
      let edited := {x with input := {x.input with statements := x.input.statements.set i next}}
      if Charge r edited t.plan i then throw (IO.userError "accepted wrong join premises")
  let k := (rules b).length
  IO.println s!"Verified {k} callers. Rejected {3*k+2} statement, {2*k} evidence and 3 Core edits."

def run : IO Unit := do
  releaseTest Second.packet.label firstTable latestTable false
  releaseTest Third.packet.label latestTable firstTable true

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller

def main : IO Unit := Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.run
