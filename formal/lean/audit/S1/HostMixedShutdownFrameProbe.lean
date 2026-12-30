import HostMixedShutdownFrameSamples

/-! Check the real frame control flow and reject loss of initialization,
    short-circuit writes, comparison, increment, or proper back edge. -/
open Makoto.S1 Raw HostLive StaticFlow CellStep
open Raw.EchoBudget.Guards.FrameLoop (valid)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo parser phases: " ++ msg))

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Mutex.Accept.Continuous.Duration.SharedEntry.inspect bs | bad "decode"
  unless valid p do bad "parser flow"
  unless Raw.EchoBudget.checked p do bad "budget"
  let some fn := p.fns[20]? | bad "frame"
  let some (pInit :: ⟨.While pHead pCond pInv pDec pBody pUnroll,pSite,pSpan⟩ :: pTail) := fn.body |
    bad "loop shape"
  let change := fun a h c l =>
    let changed := {fn with body := some (a :: ⟨.While h c pInv pDec l pUnroll,pSite,pSpan⟩ :: pTail)}
    valid {p with fns := p.fns.set 20 changed}
  if change {pInit with kind := .Let 2 (.Use (.Const (.Int "1" .Usize)))} pHead pCond pBody then
    bad "index does not start at zero"
  if change pInit pHead (.Copy 4) pBody then bad "changed flag"
  let some branchOp := pHead[2]? | bad "branch"
  let ⟨.If q pYes pNo,i,s⟩ := branchOp | bad "short circuit"
  let alter := fun left right => change pInit (pHead.set 2 ⟨.If q left right,i,s⟩) pCond pBody
  if alter pYes.tail pNo || alter pYes [] || alter pYes [⟨.Let 5 (.Use (.Const (.Bool true))),7,s⟩] then
    bad "test writes"
  let some loadAt := pBody[4]? | bad "load"
  let some addAt := pBody[5]? | bad "add"
  let some copyAt := pBody[6]? | bad "copy"
  let noInc : Schema.StmtKind := .Let 12 (.Binary .Add (.Copy 11) (.Const (.Int "0" .Usize)))
  if change pInit pHead pCond (pBody.set 4 {loadAt with kind := .Let 11 (.Load ⟨1,[]⟩)}) ||
      change pInit pHead pCond (pBody.set 5 {addAt with kind := noInc}) ||
      change pInit pHead pCond (pBody.set 6 {copyAt with kind := .Assign ⟨2,[]⟩ (.Copy 11)}) ||
      change pInit pHead pCond (pBody.take 4) then bad "back edge"
  if change pInit pHead pCond (⟨.Let 1 (.Use (.Const (.Int "0" .Usize))),8,s⟩::pBody) then
    bad "cap overwrite"
  IO.println "Echo parser guard checked the source loop and 10 refused mutations."
