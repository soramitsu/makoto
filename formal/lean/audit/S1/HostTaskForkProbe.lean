import TaskSelectionLeast
import TaskSelectionCompute
import TaskSelectionCases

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
    let b : Raw.Budget := ⟨steps,depth⟩
    let some (_,j,plan) := Search.inspect bs observe b n 9 | failCase "missing least bound"
    unless j == i && plan.fallback == v && plan.value == 7 do failCase "changed worker plan"
    let some (_,j,fb,k) := Budgeted.locate bs observe b n (· == 7) | failCase "no bound"
    unless j == i && fb == v && k == 9 do failCase "changed bound"
    for neighbor in [8,10] do
      if (Search.inspect bs observe b n neighbor).isSome then failCase "wrong least bound"
  for (steps,depth,n) in [(3,2,2),(2,2,3),(3,1,3),(3,0,3)] do
    if check p observe ⟨steps,depth⟩ n (fun _ => true) then failCase "budget refusal accepted"
  if check p observe ⟨3,2⟩ 3 (· == v) then failCase "fallback allowed as worker value"
  let some f := p.fns[i]? | failCase "absent closure"
  let broken := {p with fns := p.fns.set i {f with body := none}}
  if check broken observe ⟨3,2⟩ 3 (fun _ => true) then failCase "missing body accepted"
  if matchesPlan (bs ++ [10]) observe ⟨3,2⟩ 3 then failCase "trailing byte accepted"

private def allocating (path : String) : IO Unit := do
  let bs := (← IO.FS.readBinFile path).data.toList
  let b : Raw.Budget := ⟨40,8⟩
  let both := fun x : Nat => x == 7 || x == 8
  for fuel in [8,24] do
    let some (p,i,v,k) := Budgeted.locate bs observe b fuel both | failCase "allocation rejected"
    unless i == 8 && v == 0 && k == 13 do failCase "allocation bound"
    if (TaskProgram.extract p).isSome then failCase "unexpected constant worker"
  for x in [7,8] do
    if (Budgeted.locate bs observe b 24 (· == x)).isSome then failCase "missing allocation branch"
  for k in [12,14] do
    if (Budgeted.minimum bs observe b 24 both k).isSome then failCase "wrong allocation bound"
  if (Budgeted.locate bs observe b 6 both).isSome then failCase "short worker"
  if (Budgeted.locate (bs ++ [10]) observe b 24 both).isSome then failCase "trailing bytes"

def main (paths : List String) : IO Unit := do
  let [original,detached,wrong,changed,alloc] := paths | failCase "expected five inputs"
  allocating alloc
  passing original 0
  passing changed 4
  let drop := (← IO.FS.readBinFile detached).data.toList
  let bad := (← IO.FS.readBinFile wrong).data.toList
  for bytes in [drop,bad] do
    if matchesPlan bytes observe ⟨3,2⟩ 3 then failCase "invalid projection accepted"
    if verify bytes observe ⟨3,2⟩ 3 (· == 7) then failCase "invalid worker or join accepted"
  unless verify bad observe ⟨3,2⟩ 3 (· == 8) do failCase "wrong worker value"
  for bytes in [drop,bad] do
    if (Budgeted.locate bytes observe ⟨3,2⟩ 3 (· == 7)).isSome then failCase "unexpected bound"
    if (Search.inspect bytes observe ⟨3,2⟩ 3 9).isSome then failCase "unchecked worker"
  if (Budgeted.minimum bad observe ⟨3,2⟩ 3 (· == 7) 9).isSome then failCase "bad result"
  unless (Budgeted.minimum bad observe ⟨3,2⟩ 3 (· == 8) 9).isSome do failCase "actual result"
  let openCase := Makoto.S1.Tasks.Selection.Terminal.Example.model
  let choices := Makoto.S1.Tasks.Selection.Terminal.Search.Demo.responses
  let decideAt := Makoto.S1.Tasks.Selection.Terminal.Search.judge openCase choices
  let boot := Makoto.S1.Tasks.Selection.Terminal.Example.boot
  unless decideAt (· == 2) 4 (boot .make) == some true do failCase "atomic wrap"
  unless decideAt (fun _ => true) 3 (boot .mutex) == some false do failCase "lost callback error"
  unless decideAt (fun _ => true) 2 (boot .await) == some false do failCase "stalled join"
  unless decideAt (· == 17) 5 (boot .ask) == some false do failCase "omitted refusal"
  unless (Makoto.S1.Tasks.Selection.Terminal.Search.judge openCase
      Makoto.S1.Tasks.Selection.Terminal.Search.closed (fun _ => true) 5 (boot .ask)).isNone do
    failCase "missing oracle answers"
  IO.println "worker: 4 Core inputs, 6 passing budgets, 18 negative controls"
  IO.println "Scheduler search: 6 least bounds of 9 transitions, 12 neighboring bounds refused, 6 disabled or altered runs and 2 independent result checks."
  IO.println "Automatic bounds reproduced 9 transitions on 6 starts and 13 on 2 allocating workers. Rejected 8 incomplete workers, policies or bounds."
