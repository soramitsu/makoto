import HostTaskRoundCounterStart

/-! Run the released initializers, change only the counter operand,
    then schedule both kinds of increment with ordinary and wrapping
    words. Check that a missing or mistyped counter blocks payment. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (root)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo counter " ++ msg))

private def atCount (r : Mutex.Table) (n : Nat) : Bool :=
  decide (2 < r.cells.next) && Tasks.Selection.readCell r 2 .atomic 3 == some (Rounds.residue n)

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let a := {Growth.input with budget := {root.budget with steps := 300}}
  let some (p,r) := Rounds.release bs a [] | bad "entry"
  unless Rounds.zeroSetup p a && atCount r 0 do bad "initial word"
  let some f := p.fns[10]? | bad "main"
  let some body := f.body | bad "body"
  let some site := body[13]? | bad "constructor"
  let one := {site with kind := .Call (some 13) (.Fn 23) [.Value (.Const (.Int "1" .U64))] []}
  let changed := {p with fns := p.fns.set 10 {f with body := some (body.set 13 one)}}
  if Rounds.zeroSetup changed a then bad "nonzero operand"
  let some altered := Rounds.series changed a [] | bad "altered replay"
  unless atCount altered 1 do bad "altered word"
  let m := Rounds.fullDriver p a
  let start : Cycle.Stamp := ⟨0,0,0⟩
  let stamp := start.next true 0
  let some launch := Rounds.round m r start true 0 | bad "launch"
  unless atCount launch 0 && Rounds.workerAdds m launch 2 == 0 do bad "launch charge"
  let some ready := Rounds.selectWorker m launch 2 | bad "worker call"
  unless atCount ready 0 && Rounds.workerAdds m ready 2 == 1 do bad "missing worker action"
  let some paid := Rounds.round m ready stamp false 0 | bad "parent denial"
  let some counted := Rounds.selectWorker m paid 2 | bad "worker increment"
  let some done := Rounds.selectWorker m counted 2 | bad "worker return"
  unless atCount paid 1 && atCount counted 2 && atCount done 2 &&
      Rounds.workerAdds m counted 2 == 0 do bad "interleaved word"
  let last := EchoCounter.word ((2:Int)^64 - 1)
  let top := ready.replaceCell 2 (some ⟨.atomic,3,last⟩)
  let some parent := Rounds.round m top stamp false 0 | bad "denial wrap"
  let some worker := Rounds.selectWorker m top 2 | bad "worker wrap"
  unless atCount parent 0 && atCount worker 0 do bad "did not wrap"
  for c in [none,some ⟨.mutex,3,last⟩,some ⟨.atomic,2,last⟩] do
    let wrong := ready.replaceCell 2 c
    unless (Rounds.round m wrong stamp false 0).isNone && (Rounds.selectWorker m wrong 2).isNone do
      bad "counter mismatch"
  IO.println "Echo counted one denial and one worker increment. Both wrapped at 2^64 and refused 3 missing or mistyped cells. A nonzero constructor replayed but failed the zero check."
