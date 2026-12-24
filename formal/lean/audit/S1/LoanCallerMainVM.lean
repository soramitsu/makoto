import LoanCallerMain

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower.Main
open Sequence.Certificates.Link.Combined
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

def checkStream (label : String) (x : Stream) (expected : Location) : IO Unit := do
  let some (_,loc) := read label x | throw (IO.userError "rejected original entry")
  unless loc = expected do throw (IO.userError "wrong source locations")
  let some tree := CoreVC.Native.Verify.parse 256 x.input.core | throw (IO.userError "no Core")
  let some p := Schema.decode tree | throw (IO.userError "invalid Core")
  let replaced := Recognize.edit p 11 fun f => {f with name := ⟨"main","elsewhere"⟩}
  let countCall : Schema.Stmt := ⟨.Call none (.Fn 9) [] [],0,loc.2⟩
  let added := Recognize.edit p 11 fun f =>
    {f with body := some [countCall,⟨.Return none,1,loc.2⟩]}
  let moved := Recognize.edit p 11 fun f =>
    {f with body := some [⟨.Return none,1,loc.2⟩]}
  let value := Recognize.edit p 11 fun f =>
    {f with body := some [⟨.Return (some (.Const (.Int "1" .U8))),0,loc.2⟩]}
  let logged := Recognize.edit p 11 fun f => {f with effects := [.Io]}
  let absent := Recognize.edit p 11 fun f => {f with body := none}
  let bad := [replaced,added,moved,value,logged,absent,{p with entry := some 9}]
  for q in bad do
    if (select q).isSome then throw (IO.userError "accepted altered entry")
  let f := definition loc.1 loc.2
  let some events := MixedEntry.events (CoreVC.Calls.Mixed.direct p 32 0) f [.finish]
      (Bridge.initial []) | throw (IO.userError "entry did not finish")
  unless events.isEmpty do throw (IO.userError "unexpected main call")
  IO.println s!"Entry 11 at {loc.1.lo} returned unit with zero events. Rejected {bad.length} edits."

def run : IO Unit := do
  checkStream Second.packet.label firstTable.stream atNested
  checkStream Third.packet.label latestTable.stream atGrouped
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower.Main

def main : IO Unit := Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower.Main.run
