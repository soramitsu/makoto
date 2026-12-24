import LoanLoopsReceiptPaired

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

open Sequence.Certificates.Link.Combined

def exercise (label : String) (t : Index) (items : List Claim) (length : Nat) : IO Unit := do
  let x := t.stream
  let some r := read label x | throw (IO.userError "rejected original bytes")
  unless items.map Claim.pair == x.input.statements && t.plan.rows.length == length &&
      r.entries.length == 2 do throw (IO.userError "wrong text or length")
  let some src := String.fromUTF8? ⟨x.ofuda.toArray⟩ | throw (IO.userError "invalid bytes")
  let changes := [("bounds","overflow"),("invariant_entry","invariant_preserved"),
    ("invariant_preserved","termination"),("termination","invariant_entry"),
    ("precondition","bounds"),("overflow","postcondition"),("postcondition","overflow")]
  for (before,after) in changes do
    let field := fun s : String => "\"class\":\"" ++ s ++ "\""
    let body := src.replace (field before) (field after)
    if body == src then throw (IO.userError "ineffective change")
    let edit := {x with ofuda := body.toUTF8.data.toList}
    let some fresh := Identity.hash "ofuda" edit.ofuda | throw (IO.userError "missing digest")
    if (Recognize.Issuance.read fresh edit).isNone then throw (IO.userError "baseline refused")
    if (read fresh edit).isSome then throw (IO.userError "accepted changed classes")
  let some tree := CoreVC.Native.Verify.parse 256 x.input.core | throw (IO.userError "missing tree")
  let some p := Schema.decode tree | throw (IO.userError "missing decoded Core")
  let moved := alter p fun s => {s with site := 91}
  let some r' := verify moved | throw (IO.userError "baseline refused moved site")
  let some candidate := compile moved r'.shape | throw (IO.userError "failed to parse site change")
  if Aligned t.doc t.manifest r' candidate then throw (IO.userError "accepted moved loop")
  let some (id,goal,file) := t.manifest.rows[16]? | throw (IO.userError "missing loop obligation")
  unless id == "main::count#s3.invariant_entry.1" do throw (IO.userError "wrong position")
  let ids := ["main::count#s4.invariant_entry.1","main::count#s3.invariant_entry.2",
    "main::step#s3.invariant_entry.1","main::count#s3.termination.1"]
  for bad in ids do
    let m := {t.manifest with rows := t.manifest.rows.set 16 (bad,goal,file)}
    if Aligned t.doc m r t.plan then throw (IO.userError "accepted wrong obligation ID")
  IO.println s!"Matched {length} positions and statements. Rejected {changes.length} rehashed class changes, one moved site and {ids.length} edited IDs."

def test : IO Unit := do
  exercise Second.packet.label firstTable (borrower27 ++ scalar27) 27
  exercise Third.packet.label latestTable (borrower29 ++ scalar29) 29

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt

def main : IO Unit := Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.test
