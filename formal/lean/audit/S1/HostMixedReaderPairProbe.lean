import HostMixedReaderReady

/-! Compare the two independent environment reads and the caller
    resumed at PC 4 to the complete mixed evaluator. Vary the bytes,
    caller budget, depth, listener reply and allocation oracle. -/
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
private def envTape (left right : Host.Reply) (fd : Int) : Machine.Tape obs := fun n site =>
  let r : Host.Reply := if n == 0 then left else if n == 1 then right else ⟨fd,[]⟩
  if ok : Host.Admitted obs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback obs site.call site.initial

private def leftCases : List (Host.Reply × Int) :=
  [(⟨-4095,List.replicate 8 255⟩,7007),(⟨2,[56,48,1,2,3,4,5,6]⟩,80),
   (⟨5,[54,53,53,51,54,7,8,9]⟩,7007)]

private def rightCases : List (Host.Reply × Int) :=
  [(⟨0,List.replicate 8 50⟩,0),(⟨5,[54,53,53,51,53,7,8,9]⟩,65535),
   (⟨2,[51,255,2,3,4,5,6,7]⟩,0)]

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
  unless Receipts.Listener.onProgram p && Reader.Limit.ready p do bad "paired source guard"
  let some f := p.fns[10]? | bad "main"
  let some g := p.fns[8]? | bad "port"
  let some h := p.fns[9]? | bad "limit"
  let some t := Calls.prepare p f [] | bad "caller arguments"
  let some c := Raw.beginAt Raw.machine p 8 | bad "port control"
  let some z := Raw.beginAt Raw.machine p 9 | bad "limit control"
  let some code := g.body | bad "port body"
  let some body := h.body | bad "limit body"
  let some (stmt :: rest) := f.body | bad "caller control"
  let some head := Reader.Limit.decode rest | bad "caller header"
  let source := stmt :: rest
  for pc in [1,2,3,4] do
    let wrong := {f with body := some (source.set pc stmt)}
    if Reader.Limit.ready {p with fns := p.fns.set 10 wrong} then bad "edited caller"
  let some dst := f.locals[2]? | bad "destination"
  let badType := {f with locals := f.locals.set 2 {dst with ty := .Bool}}
  if Reader.Limit.ready {p with fns := p.fns.set 10 badType} then bad "changed U64 local"
  if Reader.Limit.ready {p with fns := p.fns.set 9 {h with body := none}} then bad "absent body"
  let mut exits := 0
  let mut starts := 0
  let mut cuts := 0
  let mut resumed := 0
  for (left,port) in leftCases do
    for (right,limit) in rightCases do
      for (depth,fd) in [(3,(-4095 : Int)),(8,1)] do
        let a := {root with budget := ⟨2,depth⟩,fuel := 2,next := 23}
        let rs := envTape left right fd
        let oracle := fun i => (i % 2 == 0) != (fd < 0)
        let seed := HostReserve.VC.actual a oracle rs
        let b : Raw.Budget := ⟨512,depth-1⟩
        let .success first := drive Raw.machine (Machine.engine obs) p g b 512 c
          (Reader.initial seed g b) | bad "port run"
        unless first.value == number port .U16 do bad s!"port {port}"
        let r : Reader.Sample obs := ⟨f,g,t,stmt.site,stmt.span,rest,code,b,512,first⟩
        let env := first.memory
        let next := Calls.boot h 9 (fresh h) b env.calls.input
        let .success second := drive Raw.machine (Machine.engine obs) p h b 512 z
          ⟨next,env.world,env.tape⟩ | bad "limit run"
        unless second.value == number limit .U64 do bad s!"limit {limit}"
        let x : Reader.Limit.Second obs := ⟨head,h,body,512,512,second⟩
        let ctrl := Reader.Limit.listener r x
        let cost := Reader.Limit.cost r x
        for (fuel,steps) in [(cost,1024),(1024,ctrl.ticks),(cost+1,ctrl.ticks+1),(1024,1024)] do
          let input := Offset.Ceiling.budgets a fuel steps
          let req := HostReserve.VC.actual input oracle rs
          let some full := project (Entry.Dispatch.start p req) | bad "complete parent"
          if fuel ≤ cost || steps ≤ ctrl.ticks then
            unless full.1 == 0 do bad "clock"
            cuts := cuts+1
          else
            let memory := Reader.Limit.final req r x
            let frame := memory.host.calls.live.store
            let some site := HostLive.prepare p f frame head.next.kind | bad "listen preparation"
            unless frame.locals[1]? == some (number port .U16) &&
                frame.locals[3]? == some (number limit .U64) &&
                memory.host.world.history.length == 2 && memory.stock.length == fuel &&
                memory.next == 23 && (memory.host.tape 0 site).val.status == fd do bad "state"
            let some later := project (Entry.Dispatch.eval p f req.budget oracle
              (fuel-cost) ctrl memory) | bad "continuation"
            unless full == later do bad "resumed mismatch"
            resumed := resumed+1
            if fuel == 1024 then
              if fd < 0 then
                unless later.1 == 1 do bad "return"
                exits := exits+1
              else
                unless later.1 == 2 do bad "handoff"
                starts := starts+1
  unless (cuts,resumed,exits,starts) == (36,36,9,9) do bad "counts"
  IO.println "Echo paired 9 environment payloads at 2 depths, 36 clock cuts and 36 resumed runs including 9 exits and 9 handoffs. Rejected 6 changes."
