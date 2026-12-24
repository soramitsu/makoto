import LoanLoopsControls

open Makoto.S1
open Loans.Nested.Borrow.Joint.Combined.Structured
open Nested Nested.Steps Nested.Canonical Nested.Canonical.LoopCheck

private def mark (clause : Schema.Clause) : Nat → Raw → Raw
  | 0,xs => xs
  | n+1,xs => xs.map fun x =>
    match x.kind with
    | .If test a b => {x with kind := .If test (mark clause n a) (mark clause n b)}
    | .While h (.Copy j) _ _ b false =>
      let kind := Schema.StmtKind.While h (.Copy j) [clause]
        [lifted (if j = 4 then 2 else 0)] (mark clause n b) false
      {x with site := 100+j,kind := kind}
    | _ => x

private def marked (clause : Schema.Clause) (f : Fragment) :=
  Recognize.edit (witness f) 9 fun g => {g with body := g.body.map (mark clause 128)}

private def deep : Nat → Fragment
  | 0 => .innerLoop
  | n+1 => .choose .innerLoop (deep n)

private def synthetic (inv : Schema.Clause) : IO Unit := do
  let forms : List Fragment := [.skip,.dispatch,.resume,.innerLoop,Samples.every,
    .seq .dispatch (.choose .skip .innerLoop),.choose (.seq .resume .skip) (.choose .skip .dispatch),
    .seq (.seq .dispatch .innerLoop) (.seq .dispatch .innerLoop),calls 64,deep 18]
  let mut total := 0
  for f in forms do
    let some r := verify (marked inv f) | throw (IO.userError "rejected a marked program")
    total := total + r.entries.length
    unless (verify (witness f)).isNone do throw (IO.userError "accepted an unmarked program")
  IO.println s!"Accepted {forms.length} annotated programs with {total} loops and refused all unmarked versions."

private def exercise (file : String) (sites : List (Nat × Nat)) : IO Unit := do
  let raw := (← IO.FS.readBinFile file).data.toList
  let some r := readBytes raw | throw (IO.userError "rejected real Core")
  unless r.entries.map (fun d => (d.site,d.slot)) = sites do throw (IO.userError "wrong sites")
  if (readBytes (raw ++ [0])).isSome || (readBytes raw.dropLast).isSome then
    throw (IO.userError "accepted edited length")
  IO.println s!"Read {raw.length} bytes at {sites} and rejected both changed lengths."

def main (args : List String) : IO Unit := do
  let first :: second :: edits := args | throw (IO.userError "missing releases")
  exercise first [(3,4),(9,7)]
  exercise second [(3,4),(12,8)]
  for edit in edits do
    let raw := (← IO.FS.readBinFile edit).data.toList
    unless (Recognize.readBytes raw).isSome do
      throw (IO.userError s!"changed operational decoding for {edit}")
    unless (readBytes raw).isNone do throw (IO.userError s!"accepted {edit}")
  IO.println s!"Rejected {edits.length} canonical Core edits admitted by the earlier operational recognizer."
  let some d := earlier.entries.head? | throw (IO.userError "missing original clause")
  synthetic d.assertion
