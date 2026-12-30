import HostMixedReaderListener

/-! Compare a checked nested reader and its resumed continuation to
    complete parent executions. Include bytes written on errors, a
    successful decimal parse, non-digits and values outside U16. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup
open Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo reader " ++ msg))

private def obs : Machine.Obs := fun _ _ => [37]
private def tape (first : Host.Reply) (fd : Int) : Machine.Tape obs := fun n site =>
  let r : Host.Reply := if n == 0 then first
    else if n == 1 then ⟨-3,List.replicate 8 42⟩ else ⟨fd,[]⟩
  if ok : Host.Admitted obs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback obs site.call site.initial

private def portCases : List (Host.Reply × Int) :=
  [(⟨-4095,List.replicate 8 255⟩,7007),(⟨0,List.replicate 8 50⟩,7007),
   (⟨1,[53,0,1,2,3,4,5,6]⟩,5),(⟨5,[54,53,53,51,53,7,8,9]⟩,65535),
   (⟨5,[54,53,53,51,54,7,8,9]⟩,7007),(⟨2,[51,255,2,3,4,5,6,7]⟩,7007),
   (⟨6,[49,50,51,52,53,54,8,9]⟩,7007),(⟨9223372036854775807,List.replicate 8 0⟩,7007)]

private def project : Entry.Dispatch.Result obs → Option (Nat × Nat × Nat × Nat × Nat × Nat)
  | .ordinary (.rejected .limit site ticks) => some (0,site,ticks,0,0,0)
  | .ordinary (.success out) => do
    guard (out.value == number 1 .U8)
    return (1,0,out.state.ticks,out.memory.host.world.history.length,out.memory.next,
      out.memory.stock.length)
  | .handoff q => some (2,Raw.Full.place Raw.machine q.ctrl.live.stack,q.ctrl.ticks,
      q.data.host.world.history.length,q.data.next,q.data.stock.length)
  | _ => none

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  unless Receipts.Listener.onProgram p && Reader.checks p do bad "source guard"
  let some f := p.fns[10]? | bad "main"
  let some g := p.fns[8]? | bad "port reader"
  let some t := Calls.prepare p f [] | bad "caller arguments"
  let some c := Raw.beginAt Raw.machine p 8 | bad "reader control"
  let some (stmt :: rest) := f.body | bad "caller control"
  let some first := f.locals.head? | bad "port destination"
  for wrong in [{f with body := some [stmt]},
      {f with locals := f.locals.set 0 {first with ty := .Bool}}] do
    if Reader.checks {p with fns := p.fns.set 10 wrong} then bad "changed caller"
  for op in [Schema.HeapOp.BoxTryNew,.VecTryReserve] do
    if Reader.checks {p with fns := p.fns ++ [{g with intrinsic := some (.Heap op)}]} then
      bad "changed allocator"
  let mut exits := 0
  let mut starts := 0
  let mut cuts := 0
  let mut resumed := 0
  for (firstReply,port) in portCases do
    for (depth,fd) in [(3,(-4095 : Int)),(8,1)] do
      let a := {root with budget := ⟨2,depth⟩,fuel := 2,next := 13}
      let rs := tape firstReply fd
      let oracle := fun i => i % 2 == 0
      let seed := HostReserve.VC.actual a oracle rs
      let b : Raw.Budget := ⟨512,depth-1⟩
      let .success out := drive Raw.machine (Machine.engine obs) p g b 512 c
        (Reader.initial seed g b) | bad "standalone"
      unless out.value == number port .U16 do bad s!"port {port}"
      let ctrl := Raw.Nesting.resume (Reader.saved stmt.site stmt.span rest) out.state.ticks
      let cost := out.choices.length+1
      for (fuel,steps) in [(cost,512),(512,ctrl.ticks),(cost+1,ctrl.ticks+1),(512,512)] do
        let x := Offset.Ceiling.budgets a fuel steps
        let req := HostReserve.VC.actual x oracle rs
        let some full := project (Entry.Dispatch.start p req) | bad "complete parent"
        if fuel ≤ cost || steps ≤ ctrl.ticks then
          unless full.1 == 0 do bad "clock"
          cuts := cuts+1
        else
          let memory := Reader.resumed req f t out
          unless memory.host.calls.live.store.locals[0]? == some (number port .U16) &&
              memory.host.world.history.length == 1 && memory.stock.length == fuel &&
              memory.next == 13 do bad "restored caller"
          let some later := project (Entry.Dispatch.eval p f req.budget oracle
            (fuel-cost) ctrl memory) | bad "continuation"
          unless full == later do bad "resumed mismatch"
          resumed := resumed+1
          if fuel == 512 then
            if fd < 0 then
              unless later.1 == 1 do bad "return"
              exits := exits+1
            else
              unless later.1 == 2 do bad "handoff"
              starts := starts+1
  unless (cuts,resumed,exits,starts) == (32,32,8,8) do bad "counts"
  IO.println "Echo compared 8 port replies at 2 depths, 32 clock cuts and 32 resumed runs including 8 exits and 8 handoffs. Rejected 4 changes."
