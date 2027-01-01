import WindowsLaunchFinished

/-! Exercise the same budget for every ordinary entry and test.
    A declaration marked mayDiverge must never be treated as a total launch. -/
open Makoto.S1 Schema Raw Full WindowsSource.Launch
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def obs : HostBox.Obs := fun _ _ => []

private def runOne (p : Schema.Program) (f : Func) (i : Nat) : IO Unit := do
  let budget : Budget := ⟨8192,64⟩
  let req : HostBox.Request obs :=
    ⟨i,[],budget,HostReserve.VC.Bound.threshold budget,fun _ => true,17,
      fun _ a => Host.fallback obs a.call a.initial,Effects.World.finite [],Calls.noInput⟩
  match HostReserve.enter p req with
  | .success out =>
    if f.test && out.value != Full.unit then failed s!"test value at {i}"
  | .rejected .limit _ _ =>
    unless f.mayDiverge do failed s!"limited total launch {p.package} {i}"
  | _ => failed s!"unexpected stop at {i}"
  let .rejected .limit _ _ := HostReserve.enter p {req with fuel := 0}
    | failed s!"bad fuel control at {i}"

def main (args : List String) : IO Unit := do
  let [dir] := args | failed "inputs directory"
  let mut tests := 0
  let mut mains := 0
  for name in ["codec","crypto","divrem","echo","files","fill","gate","ledger","mask",
      "octet","pair","search","tls","transfer","workspace"] do
    let bs := (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")).data.toList
    let some p := Raw.decodeAll bs | failed name
    let some fid := p.entry | failed "entry"
    let some ids := Generated.remaining p | failed "task set"
    unless p.package == name && ready p ids fid do failed s!"{name} signature"
    if ready p ids p.fns.length then failed "nonexistent entry"
    let selected := entries p ids fid
    unless selected.any (fun x => x.2 == fid) == (name != "echo") do failed "ordinary launch"
    for (f,i) in selected do
      let partialFn := {f with mayDiverge := true}
      let edited := {p with fns := p.fns.set i partialFn}
      if f.test && ready edited ids fid then failed "test marked mayDiverge"
      if (finiteEntries edited ids fid).any (fun x => x.2 == i) then failed "launch marked mayDiverge"
      unless f.mayDiverge == (name == "gate" && fid == i) do failed "termination mode"
      if f.test then
        if ready p (i::ids) fid then failed "scheduled test"
        tests := tests + 1
      if fid == i then mains := mains + 1
      runOne p f i
    IO.println s!"{name} checked {selected.length} launches."
    (← IO.getStdout).flush
  unless mains == 14 && tests == 19 do failed "launch coverage"
  IO.println "13 total entries, one retrying entry and 19 tests. Checked 33 limits, 33 declarations marked mayDiverge, 19 scheduled tests and 15 missing entries."
