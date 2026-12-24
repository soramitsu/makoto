import LoanStep

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Step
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
  unless Charge r x t.plan i do throw (IO.userError "rejected original helper")
  let text := Print.render r
  unless text == (generated r).statement do throw (IO.userError "source printer changed")
  let change := fun s => {x with input := {x.input with statements := (x.input.statements.modify i (fun a => (a.1,s)))}}
  let edits := [text ++ " ",text.replace "x0_x" "fresh",text.replace "(1 : Int)" "(2 : Int)"]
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
  let other := t.manifest.rows.length - (if i+1 = t.manifest.rows.length then 2 else 1)
  let alternate := x.input.evidence[other]?.getD []
  let swapped := {x with input := {x.input with evidence := x.input.evidence.set i alternate}}
  if Charge r swapped t.plan i then throw (IO.userError "accepted swapped weights")

def test (label : String) (t : Index) : IO Unit := do
  let some _ := read label t.stream | throw (IO.userError "rejected original stream")
  let some core := CoreVC.Native.Verify.parse 256 t.stream.input.core |
    throw (IO.userError "missing tree")
  let some p := Schema.decode core | throw (IO.userError "undecodable Core")
  let moved := Recognize.edit p 10 fun f =>
    {f with body := f.body.map fun b => b.modify 0 fun s => {s with site := 15}}
  let rename := Recognize.edit p 10 fun f =>
    {f with locals := f.locals.modify 0 fun d => {d with origin := .Source "fresh" 0}}
  let badSub := Recognize.edit p 10 fun f =>
    {f with body := f.body.map fun b => b.modify 1 fun s =>
      {s with kind := .Let 2 (.Binary .Sub (.Copy 0) (.Const (.Int "2" .U8)))}}
  for prior in [moved,rename] do
    if (LoopCheck.verify prior).isNone then throw (IO.userError "unexpected baseline rejection")
  for changed in [moved,rename,badSub] do
    if (origin changed).isSome then throw (IO.userError "accepted changed Core")
  let n := t.manifest.rows.length
  rowTest t (n-2) .overflow
  rowTest t (n-1) .result
  IO.println s!"Verified positions {n-1} and {n}. Rejected 6 statement, 4 evidence and 3 Core edits."

def run : IO Unit := do
  test Second.packet.label firstTable
  test Third.packet.label latestTable

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Step

def main : IO Unit := Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Step.run
