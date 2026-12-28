import DataLemmaSum
import DataBytes

/-! Exercise the proved decision procedure on both ledger applications.
    The controls edit in-memory terms or syntax and never write the package. -/
open Makoto.S1 Schema Raw Full Goal

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def controls (p : Program) (g : Obligation) : IO Unit := do
  unless SumLaw.accepts p g do failed s!"ledger sum law failed at {g.site}"
  if SumLaw.accepts p {g with hyps := []} then failed "accepted without bounds"
  if SumLaw.accepts p {g with claim := .prop false} then failed "accepted false"
  if SumLaw.accepts p {g with cls := .assertion} then failed "accepted the wrong class"
  let .bin .eq a (.bin .add b _) := g.claim | failed "unexpected conclusion"
  if SumLaw.accepts p {g with claim := a.eq (.bin .add b (.int 1))} then failed "wrong replacement"
  let [f] := p.specFns | failed "unexpected specifications"
  let ⟨.If c t e,ty,sp⟩ := f.body | failed "unexpected sum body"
  let changed := {f with body := ⟨.If c {t with kind := .Int "1"} e,ty,sp⟩}
  if SumLaw.accepts {p with specFns := [changed]} g then failed "accepted a different base case"
  IO.println s!"Ledger sum law at {g.site} accepted. Five mutations rejected."

def main (files : List String) : IO Unit := do
  let [file] := files | failed "expected a single ledger.json Core file"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some tree := jsonAt (bytes.length+1) bytes | failed "invalid Core JSON"
  -- DataBytes.packQuickEq gives the canonical encoding without a deep call stack.
  unless Windows.CoreBytes.encode (bytes.length+1) tree == some (packQuick bytes) do failed "noncanonical Core"
  let some p := Schema.decode tree | failed "invalid Core"
  unless p.package == "ledger" do failed "expected ledger"
  let [f] := p.fns.filter (fun f => f.name.modName == "ledger" && f.name.name == "transfer")
    | failed "expected ledger::transfer"
  let some gs := goals p f | failed "could not generate transfer obligations"
  let laws := gs.filter (fun g => decide (g.cls = .lemmaLaw))
  unless laws.map (·.site) == [some 21,some 22] do failed "expected transfer sites 21 and 22"
  for g in laws do controls p g
