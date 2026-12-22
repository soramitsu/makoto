import LoanCallerBorrow

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower
open Sequence.Certificates.Link.Combined
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
open Lengths.SourceValues (Octet ValidPair)
open MakotoPkg.m_main (T_Pair)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

def zeroed (raw : Bytes) : IO Bytes := do
  let some c := EvidenceRead.read raw | throw (IO.userError "bad certificate")
  let edited := {c with weights := c.weights.map fun ws => ws.map fun _ => 0}
  let some result := EvidenceWire.canonical edited | throw (IO.userError "unable to encode edit")
  let some again := EvidenceRead.read result | throw (IO.userError "edit did not decode")
  unless result != raw && again.weights.all (fun ws => ws.all (· == 0)) do
    throw (IO.userError "ineffective weight edit")
  return result

def edits (p : Schema.Program) : IO Unit := do
  let lost := Recognize.edit p 5 fun f => {f with requires := []}
  let site := Recognize.edit p 6 fun f =>
    {f with body := f.body.map fun b => b.modify 3 fun s => {s with site := 91}}
  let renamed := Recognize.edit p 7 fun f =>
    {f with locals := f.locals.modify 0 fun d => {d with origin := .Source "fresh" 0}}
  let reordered := Recognize.edit p 8 fun f =>
    {f with body := f.body.map fun b => b.reverse}
  for changed in [lost,site,renamed,reordered] do
    if Exact changed then throw (IO.userError "accepted wrong borrower declarations")

def verifyRelease (label : String) (t : Index) : IO Unit := do
  let x := t.stream
  let some _ := read label x | throw (IO.userError "rejected original stream")
  let some j := CoreVC.Native.Verify.parse 256 x.input.core | throw (IO.userError "invalid Core")
  let some p := Schema.decode j | throw (IO.userError "no Core projection")
  edits p
  let some e := first16 (t.certs.map Cert.toExpected) | throw (IO.userError "missing identities")
  let some b := first16 x.input.evidence | throw (IO.userError "missing evidence")
  unless Checks e b do throw (IO.userError "rejected original weights")
  for (a,i) in claims.zipIdx do
    unless a.statement == Print.render (i+1) do throw (IO.userError "printer changed")
    let statements := x.input.statements.set i (a.id,a.statement ++ " ")
    if statements.take 16 = claims.map Claim.pair then throw (IO.userError "accepted changed formula")
    let some raw := x.input.evidence[i]? | throw (IO.userError "missing file")
    let replaced := x.input.evidence.set i (← zeroed raw)
    let some next := first16 replaced | throw (IO.userError "changed prefix length")
    if Checks e next then throw (IO.userError s!"accepted zero weights at {i+1}")
  let crossed := {b with g9 := b.g10, g10 := b.g9}
  if Checks e crossed then throw (IO.userError "accepted exchanged slice evidence")
  let other := {b with g9 := b.g1, g1 := b.g9}
  if Checks e other then throw (IO.userError "accepted mismatched routes")
  IO.println s!"Verified all {t.manifest.rows.length} rows. Rejected 16 text, 18 file and 4 Core edits."

def run : IO Unit := do
  verifyRelease Second.packet.label firstTable
  verifyRelease Third.packet.label latestTable
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower

def main : IO Unit := Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower.run
