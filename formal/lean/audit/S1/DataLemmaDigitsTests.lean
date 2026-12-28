import DataLemmaDigits
import DataBytes

/-! Exercise all three additional laws on the linked Norito Core already
    checked for canonical encoding by real_goals.py. -/
open Makoto.S1 Schema Raw Full Goal
private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def controls (p : Program) (g : Obligation) : IO Unit := do
  unless DigitLaw.accepts p g do failed s!"rejected original law at {g.site}"
  if DigitLaw.accepts p {g with hyps := []} then failed "missing hypotheses"
  if DigitLaw.accepts p {g with binders := []} then failed "missing variable types"
  if DigitLaw.accepts p {g with claim := .prop false} then failed "different claim"
  if DigitLaw.accepts p {g with cls := .assertion} then failed "different class"
  for i in [69,70,71] do
    let some f := p.specFns[i]? | failed "missing specification"
    let ⟨.If c t e,ty,sp⟩ := f.body | failed "unexpected specification body"
    let bad := {f with body := ⟨.If c e t,ty,sp⟩}
    if DigitLaw.accepts {p with specFns := p.specFns.set i bad} g then failed s!"swapped arms in {i}"
  IO.println s!"Norito digit law at {g.site} accepted. Seven mutations rejected."

def main (files : List String) : IO Unit := do
  let [file] := files | failed "expected a single norito.json Core file"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some p := (jsonAt (bytes.length+1) bytes).bind Schema.decode | failed "invalid Core"
  unless p.package == "norito" do failed "expected norito"
  unless DigitLaw.recognized p do failed "changed definitions"
  for (name,sites) in [("put_le",[9,15]),("put_prefix",[24])] do
    let [f] := p.fns.filter (fun f => f.name.modName == "payload" && f.name.name == name)
      | failed s!"missing payload::{name}"
    let some gs := goals p f | failed s!"no goals for {name}"
    let laws := gs.filter (fun g => decide (g.cls = .lemmaLaw))
    unless laws.map (·.site) == sites.map some do failed s!"unexpected sites in {name}"
    for g in laws do controls p g
