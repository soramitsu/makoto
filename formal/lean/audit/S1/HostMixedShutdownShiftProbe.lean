import HostMixedShutdownShiftSamples
import EchoWritebackCode

/-! Check the actual suffix shift and its worker writeback slots.
    Refuse modifications to the loop inputs, test and progress. -/
open Makoto.S1 Raw HostLive StaticFlow CellStep
open Raw.EchoBudget.Guards.ShiftLoop (valid)
open Mutex.Accept.Continuous.Duration.SharedEntry.Walk
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo shift " ++ msg))

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Mutex.Accept.Continuous.Duration.SharedEntry.inspect bs | bad "decode"
  unless valid p && Send.writeTypes p && Full.Goal.EchoWriteback.verify p do bad "checks"
  let some f := p.fns[6]? | bad "missing function"
  let declared := fun (q : Schema.Program) =>
    q.fns[6]?.any fun g => g.intrinsic.isNone && Full.Calls.signature g
  unless declared p do bad "shift declaration"
  let signature := fun g => declared {p with fns := p.fns.set 6 g}
  if signature {f with body := none} || signature {f with intrinsic := some (.Heap .VecNew)} then
    bad "changed shift declaration"
  let some (a :: b :: c :: d :: ⟨.While head cond inv dec body hint,pc,span⟩ :: rest) := f.body |
    bad "loop shape"
  let init := [a,b,c,d]
  let altered := fun setup h flag code site =>
    let loop := Schema.Stmt.mk (.While h flag inv dec code hint) site span
    let changed := {f with body := some (setup ++ loop :: rest)}
    valid {p with fns := p.fns.set 6 changed}
  let setup := fun i k => altered (init.set i ⟨k,0,span⟩) head cond body pc
  if setup 0 (.Let 3 (.Use (.Const (.Int "1" .Usize)))) ||
      setup 1 (.Let 4 (.Binary .Sub (.Copy 1) (.Copy 2))) ||
      setup 2 (.Let 5 (.Use (.Copy 2))) || setup 3 (.Let 6 (.Use (.Copy 1))) then
    bad "changed initialization"
  if altered init [] cond body pc || altered init head (.Copy 6) body pc ||
      altered init head cond body 5 ||
      altered init [⟨.Let 7 (.Binary .Le (.Copy 6) (.Copy 5)),5,span⟩] cond body pc then
    bad "loop comparison"
  let update := fun i k => altered init head cond (body.set i ⟨k,0,span⟩) pc
  if update 1 (.Let 9 (.Binary .Add (.Copy 6) (.Const (.Int "2" .Usize)))) ||
      update 2 (.Assign ⟨6,[]⟩ (.Copy 8)) || update 3 (.Assign ⟨5,[]⟩ (.Copy 1)) ||
      update 7 (.Assign ⟨6,[]⟩ (.Copy 8)) || update 7 (.Call none (.Fn 6) [] []) then
    bad "loop update"
  let some worker := p.fns[7]? | bad "worker"
  let change := fun g => {p with fns := p.fns.set 7 g}
  if Send.writeTypes (change {worker with locals := worker.locals.take 32}) ||
      Full.Goal.EchoWriteback.verify (change {worker with body := some []}) then
    bad "changed writeback"
  IO.println "Echo shift checked the decoded loop and rejected 13 loop edits, 2 declaration edits and 2 worker edits."
