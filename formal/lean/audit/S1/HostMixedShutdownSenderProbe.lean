import HostMixedShutdownSenderComplete

/-! Inspect the decoded echo sender. Exercise the positive path
    and reject changes to the initialization, send, return, count
    update and report writes on which the clock depends. -/
open Makoto.S1 Raw HostLive StaticFlow CellStep
open Raw.EchoBudget.Guards.SendLoop (valid)
open Mutex.Accept.Continuous.Duration.SharedEntry.Walk
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo sender " ++ msg))

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Mutex.Accept.Continuous.Duration.SharedEntry.inspect bs | bad "decode"
  unless Send.check p && valid p && Raw.EchoBudget.checked p do bad "sender checks"
  let some f := p.fns[5]? | bad "missing function"
  let some (init :: ⟨.While head cond inv dec body hint,pc,span⟩ :: rest) := f.body |
    bad "loop shape"
  let altered := fun a h c l =>
    let changed := {f with body := some (a :: ⟨.While h c inv dec l hint,pc,span⟩ :: rest)}
    valid {p with fns := p.fns.set 5 changed}
  if altered {init with kind := .Let 4 (.Use (.Const (.Int "1" .Usize)))} head cond body then
    bad "nonzero count"
  if altered init head (.Copy 4) body || altered init [] cond body then bad "comparison"
  let some cmd := body[1]? | bad "host call"
  let .Call d _ args ghosts := cmd.kind | bad "host opcode"
  let some branch := body[8]? | bad "return branch"
  let .If q yes no := branch.kind | bad "status condition"
  let invalid := fun i k => altered init head cond (body.set i ⟨k,0,span⟩)
  if invalid 1 (.Call d (.Fn 29) args ghosts) ||
      invalid 1 (.Call d (.Fn 30) [.Mut ⟨4,[]⟩] ghosts) then bad "changed send"
  if invalid 8 (.If q no yes) || invalid 8 (.If (.Copy 5) yes no) then bad "return gate"
  if invalid 9 (.Let 12 (.Cast (.Copy 7) .Usize false)) ||
      invalid 10 (.Let 13 (.Binary .Add (.Copy 4) (.Copy 4))) ||
      invalid 11 (.Assign ⟨4,[]⟩ (.Copy 12)) then bad "changed count"
  if invalid 12 (.Assign ⟨2,[]⟩ (.Copy 4)) then bad "request write"
  unless EchoSend.verify bs do bad "verified sender"
  IO.println "Echo sender checked the real request and rejected 11 changes."
