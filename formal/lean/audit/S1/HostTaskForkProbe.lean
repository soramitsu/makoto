import HostTaskAgreement

/-! The failing postcondition edit returns eight at runtime. Its
    execution must disagree with seven and fail the combined check. -/
open Makoto.S1 Schema Raw.Full GateRaw HostReserve.VC.Scheduled.Fork
set_option autoImplicit false

private def observe : Obs := fun _ _ => []
private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private def passing (path : String) (fallback : Nat) : IO Unit := do
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := Release.decode bs | failCase "invalid Core"
  let some (i,v) := TaskProgram.launch p | failCase "missing launch"
  unless i == 8 && v == fallback do failCase "wrong closure index or fallback"
  for (steps,depth,n) in [(3,2,3),(4,3,5),(20,8,36)] do
    unless matchesPlan bs observe ⟨steps,depth⟩ n &&
        check p observe ⟨steps,depth⟩ n (· == 7) do failCase "worker result or cost"
  for (steps,depth,n) in [(3,2,2),(2,2,3),(3,1,3),(3,0,3)] do
    if check p observe ⟨steps,depth⟩ n (fun _ => true) then failCase "budget refusal accepted"
  if check p observe ⟨3,2⟩ 3 (· == v) then failCase "fallback allowed as worker value"
  let some f := p.fns[i]? | failCase "absent closure"
  let broken := {p with fns := p.fns.set i {f with body := none}}
  if check broken observe ⟨3,2⟩ 3 (fun _ => true) then failCase "missing body accepted"
  if matchesPlan (bs ++ [10]) observe ⟨3,2⟩ 3 then failCase "trailing byte accepted"

def main (paths : List String) : IO Unit := do
  let [original,detached,wrong,changed] := paths | failCase "expected four inputs"
  passing original 0
  passing changed 4
  let drop := (← IO.FS.readBinFile detached).data.toList
  let bad := (← IO.FS.readBinFile wrong).data.toList
  for bytes in [drop,bad] do
    if matchesPlan bytes observe ⟨3,2⟩ 3 then failCase "invalid projection accepted"
    if verify bytes observe ⟨3,2⟩ 3 (· == 7) then failCase "invalid worker or join accepted"
  unless verify bad observe ⟨3,2⟩ 3 (· == 8) do failCase "wrong worker value"
  IO.println "worker: 4 Core inputs, 6 passing budgets, 18 negative controls"
