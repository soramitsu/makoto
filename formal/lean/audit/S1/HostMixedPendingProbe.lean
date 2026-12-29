import HostMixedPending

/-! Change the absolute starting index and force both shared-wrapper
    refusals. Mutate the step ceiling, entry fuel and listener response
    before any launch. Compare every cut with actual scheduler steps. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Coverage.Transcript.Startup
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo cursor control " ++ msg))

private def packet (k n steps : Nat) (o : Heap.Oracle) :=
  HostReserve.VC.actual (Coverage.Transcript.Startup.input k n steps) o (inputsAt 1)

private def checked (p : Schema.Program) (a : HostBox.Request emptyObs) : Mutex.Machine :=
  let tail := Clock.checkedTail p (Offset.origin a) root.budget
  Constructor.machine p a.budget a.oracle (Offset.shift a.next tail)

private def refused (p : Schema.Program) (k granted : Nat) : IO Unit := do
  let req := packet k 32 128 (fun j => j == k+granted)
  let .handoff q := Entry.Dispatch.start p req | bad "no handoff on refusal"
  unless q.data.next == k do bad "initial cursor"
  let m := checked p req
  let turns := if granted == 0 then 6 else 3
  let some (.exit x) := execute m (Tasks.initial 10 q)
    (List.replicate turns (1,false)) | bad s!"wrapper at index {k+granted}"
  let .running _ := Offset.advance m (turns-1) (Clock.pool q) q | bad "premature refusal"
  let .exit y := Offset.advance m 7 (Clock.pool q) q | bad "lost refusal"
  unless x == number 2 .U8 && x == y do bad "wrong refusal result"

private def accepted (p : Schema.Program) (k : Nat) : IO Unit := do
  let o := fun j => j == k || j == k+1
  let req := packet k 32 128 o
  let .handoff q := Entry.Dispatch.start p req | bad "no handoff on success"
  let m := checked p req
  let some (.running t) := execute m (Tasks.initial 10 q)
    (List.replicate 7 (1,false) ++ [(1,true)]) | bad "first launch"
  let .running cut := Offset.advance m 9 (Clock.pool q) q | bad "lost launch"
  let some (.live 10 v) := cut.tasks.read 1 | bad "missing listener"
  unless v.ctrl.ticks == 57 && v.data.next == k+2 && cut.tasks.next == 2 do
    bad "advanced past spawn choice"
  let some (.running accepted) := execute m (.running cut) [(1,true)] | bad "refused valid choice"
  let some (.running noChild) := execute m (.running cut) [(1,false)] | bad "lost denial"
  unless accepted.tasks.next == 3 && noChild.tasks.next == 2 do bad "wrong branch"
  for n in [29,30,33,35,56] do
    let short := Entry.recap req n
    let .handoff z := Entry.Dispatch.start p short | bad "missed short handoff"
    let service := checked p short
    let .fault .limit := Offset.advance service 7 (Clock.pool z) z | bad s!"missing fault at {n}"
    let count := if n == 29 then 2 else if n == 30 then 3 else if n == 33 then 4
      else if n == 35 then 6 else 7
    let some (.fault .limit) := execute service (Tasks.initial 10 z) (List.replicate count (1,false))
      | bad s!"raw scheduler at {n}"
  let some (.live 10 parent) := t.tasks.read 1 | bad "no parent"
  let some (.live 14 child) := t.tasks.read 2 | bad "no child"
  unless parent.data.next == k+2 && child.data.next == k+2 &&
    parent.ctrl.ticks == 62 && child.ctrl.ticks == 0 do bad "child or parent cursor"
  let .ordinary (.rejected .limit ..) := Entry.Dispatch.start p {req with fuel := 31}
    | bad "missing fuel refusal"
  let .ordinary (.rejected .limit ..) := Entry.Dispatch.start p (Entry.recap req 28)
    | bad "missing step refusal"
  let .ordinary (.success reply) := Entry.Dispatch.start p {req with tape := inputsAt (-2)}
    | bad "lost listener error"
  unless reply.value == number 1 .U8 do bad "listener status"

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,r) := Entry.Transcript.listen bs 1 | bad "source transcript"
  unless r.length == 32 && r.ctrl.ticks == 28 do bad "listener accounting"
  for k in [0,17,100003] do
    accepted p k
    refused p k 0
    refused p k 1
  IO.println ("Echo at indices 0, 17 and 100003 preserved 3 launches, 6 wrapper refusals, " ++
    "6 entry limits and 3 listener exits. Replayed 15 clock faults and both spawn choices.")
