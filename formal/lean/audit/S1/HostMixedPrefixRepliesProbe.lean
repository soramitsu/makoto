import HostMixedPrefixReplies
import HostMixedReceiptListener

/-! Echo depth two stops at the first nested parser call. Check the
    exact consumed environment replies and try independent answers
    after the parser would have started. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
open Coverage.Transcript.Startup.Offset.Answers.Prefix (tapeAt)
open Entry.Transcript (summary unused)
open Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo prefix replies " ++ msg))

private def missing : Host.Reply := ⟨-3,List.replicate 8 9⟩

private def port (digit : Fin 256) : Host.Reply :=
  ⟨4,[55,48,48,digit,9,9,9,9]⟩

private def inputs (which : Nat) (reply : Host.Reply) (later : Int) :
    Machine.Tape emptyObs := fun n site =>
  let r : Host.Reply :=
    if n < which then missing
    else if n == which then reply else ⟨later,List.replicate 8 7⟩
  if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs site.call site.initial

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  -- Listener.exactEcho permits reuse of the decoded program.
  unless Receipts.Listener.onProgram p do bad "source"
  let a := {root with budget := ⟨2,2⟩,fuel := 2}
  let mut runs := 0
  let mut changed := 0
  for which in [0,1] do
    let q := reference a (inputs which (port 55) (-2)) 32
    let some (.terminal,log) := Front.read p q | bad "missing terminal prefix"
    let expected : List (Host.Record × Int × Host.Bytes) :=
      List.replicate which (.envGet,missing.status,missing.written) ++
        [(.envGet,4,(port 55).written)]
    unless decide (summary log = expected) && tapeAt q.tape log do bad "reply order"
    let some (site,_) := log.getLast? | bad "empty trace"
    for later in [(-4095 : Int),-1,2] do
      let rs := inputs which (port 55) later
      unless tapeAt rs log && (unused rs log 0 site).val.status == later do bad "suffix"
      for (n,steps) in [(0,100),(512,1),(512,512)] do
        let z := HostReserve.VC.actual (budgets {a with next := 7} n steps) (fun _ => true) rs
        let .ordinary (.rejected .limit pos ticks) := Entry.Dispatch.start p z | bad "result"
        if n == 512 && steps == 512 then
          unless pos == 12 && decide (ticks ≥ 12) do bad "parser"
        runs := runs + 1
    for other in [missing,port 56] do
      if tapeAt (inputs which other (-2)) log then bad "changed consumed reply"
      changed := changed + 1
  unless (runs,changed) == (18,4) do bad "counts"
  IO.println "Echo checked two consumed environment prefixes, 18 suffix and budget combinations, and 4 changed answers."
