import HostLedgerProof

/-! Check original bodies, instantiated laws and declarations together. -/
open Makoto.S1 Schema Raw Full Raw.Full.Goal HostReserve.VC.Package
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected ledger Core"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some p := Raw.decodeAll bytes | failCase "ledger decode"
  unless Ledger.recognized p do failCase "ledger specification"
  let mut bodies := 0
  let mut laws := 0
  let mut counts := []
  for f in p.fns do
    if f.body.isSome then
      let some qs := goals p f | failCase "body questions"
      counts := counts ++ [qs.length]
      for g in qs do
        unless Ledger.accepts p g do failCase s!"missed {f.name.name} site {g.site} # {bodies}"
        if g.cls == .lemmaLaw then laws := laws+1 else bodies := bodies+1
        if Ledger.accepts p {g with claim := .no} || Ledger.accepts p {g with hyps := []} then
          failCase s!"altered body {f.name.name} {g.site}"
  unless counts == [7,4,4,39] && bodies == 52 && laws == 2 do failCase "ledger inventory"
  unless (Ledger.complete bytes).isSome do failCase "ledger package"
  if Derived.all Ledger.rule {p with specFns := []} || (Ledger.complete (bytes ++ [10])).isSome then
    failCase "missing sum or trailing bytes"
  IO.println "Ledger, 52 body questions, 2 call laws, 110 controls"
