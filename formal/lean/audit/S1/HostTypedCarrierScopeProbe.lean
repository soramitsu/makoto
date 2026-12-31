import HostTypedCarrierScope

/-! Check all free occurrences and quantify only over inhabited types.
    A match binds its payload in the selected arm alone. -/
open Makoto.S1 Schema Raw.Full.Goal Carriers
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
open Ukehi Discharged
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def controls (p : Schema.Program) : IO Unit := do
  let x := Term.var (.bound 7)
  let y := Term.var (.bound 8)
  let w := Ty.Int .U64
  let f := Term.prop false
  let valid := fun a => Carriers.Scope.valid p 64 (.example a)
  unless valid (.all 7 w (.any 7 w (x.eq x))) &&
    valid (.pick w none (some 7) .nil (x.eq x) f) do fail "scope"
  for a in [Term.var (.free 0 w), x, .all 7 w (.any 7 w (x.eq y)),
      .pick w none (some 7) x f f, .pick w none (some 7) .nil f x,
      .pick w none none .nil x f, .any 7 (.Seq w) f, .all 7 (.Struct p.types.length) f] do
    if valid a then fail "illegal variable or empty quantified domain"

private def scan (p : Schema.Program) (t : Packet) : IO (Nat × Nat × Nat) := do
  let mut occurrences := 0
  let mut quantifiers := 0
  for c in rows t do
    unless Carriers.Scope.valid p 64 c do fail "claim"
    for a in Carriers.Scope.terms c do
      occurrences := occurrences + (Carriers.Scope.names a).length
      quantifiers := quantifiers + (Carriers.Scope.quantified a).length
  IO.println s!"{p.package} {(rows t).length} claims, {occurrences} free occurrences, {quantifiers} quantifiers"
  (← IO.getStdout).flush
  return ((rows t).length,occurrences,quantifiers)

def main (args : List String) : IO Unit := do
  let [root] := args | fail "inputs"
  let mut total := 0
  let mut count := 0
  let mut quant := 0
  for name in ["ledger","codec","crypto","divrem","echo","files","fill","gate","mask",
      "octet","pair","search","tls","transfer","workspace"] do
    let bs := (← IO.FS.readBinFile (System.FilePath.mk root / (name ++ ".json"))).data.toList
    let some (p,t) := Carriers.check bs 64 | fail name
    unless p.package == name do fail "wrong package"
    controls p
    let (n,k,m) ← scan p t
    total := total+n
    count := count+k
    quant := quant+m
  unless total == 852 && count == 64527 && quant == 2272 do fail "changed coverage"
  IO.println "Checked 852 claims, 64527 free occurrences and 2272 quantifiers. Rejected 120 controls."
