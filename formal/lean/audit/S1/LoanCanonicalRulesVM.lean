import LoanCanonicalRulesApplied

open Makoto.S1
open Loans.Nested.Borrow.Joint.Combined.Structured.Nested
open Steps Canonical Canonical.Infer

private def edit (p : Schema.Program) (i : Nat) (change : Schema.Func → Schema.Func) :=
  {p with fns := p.fns.modify i change}

private def exercise (file : String) (f : Fragment) (fuel size : Nat) : IO Unit := do
  let some tree := CoreVC.Native.Verify.parse 256 (← IO.FS.readBinFile file).data.toList |
    throw (IO.userError "Core parse")
  let some p := Schema.decode tree | throw (IO.userError "Core decode")
  unless accepts p f fuel size do throw (IO.userError "refused a published procedure")
  let bad : List Schema.Program := [
    edit p 9 (fun g => {g with ensures := []}),
    edit p 9 (fun g => {g with requires := g.ensures}),
    edit p 9 (fun g => {g with effects := [.Io]}),
    edit p 9 (fun g => {g with mayDiverge := true}),
    edit p 9 (fun g => {g with body := some []}),
    edit p 10 (fun g => {g with requires := []}),
    edit p 10 (fun g => {g with ensures := []}),
    edit p 10 (fun g => {g with effects := [.Alloc]})]
  for x in bad do
    if accepts x f fuel size then throw (IO.userError "accepted an edited declaration")
  if accepts p f 0 size || accepts p f fuel (size-1) || accepts p .skip fuel size then
    throw (IO.userError "accepted an altered control tree")
  IO.println "Accepted a decoded counter and rejected 11 changes."

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "expected two Core files")
  exercise a .innerLoop 13 2
  exercise b Release.fragment 16 3
  let forms : List Fragment := [.skip,.dispatch,.resume,.innerLoop,
    .seq .dispatch (.choose .skip .innerLoop), .choose (.seq .resume .skip) (.choose .skip .dispatch),
    calls 64]
  for f in forms do
    unless accepts (witness f) f (depth f+8) (width f) do
      throw (IO.userError "failed synthetic body")
  IO.println "Accepted seven synthetic bodies."
