import HostMixedShallowCut

/-! At depth two only positive lengths one through five should reach
    the nested parser. Exercise each length with arbitrary digit bytes,
    out-of-range statuses and both signs of the listener descriptor.
    Check the exact source site and clock, the two ordinary copies,
    the diagnostic return and the separate fresh handle. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup
open Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo shallow " ++ msg))

private def obs : Machine.Obs := fun _ _ => [37]
private def envTape (left right : Host.Reply) (fd : Int) : Machine.Tape obs := fun n site =>
  let r : Host.Reply := if n == 0 then left else if n == 1 then right else ⟨fd,[]⟩
  if ok : Host.Admitted obs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback obs site.call site.initial

open Reader.Limit.Decision

private def skipped : List Host.Reply :=
  [⟨-4095,List.replicate 8 255⟩,⟨0,List.replicate 8 0⟩,⟨6,List.replicate 8 53⟩,
   ⟨9223372036854775807,List.replicate 8 54⟩]

private def digits : List Host.Reply :=
  ([1,2,3,4,5] : List Int).flatMap fun i =>
    [⟨i,[54,53,53,51,53,7,8,9]⟩,⟨i,[255,53,53,51,54,7,8,9]⟩]

private def readerPairs : List (Host.Reply × Host.Reply × Nat) :=
  skipped.flatMap (fun a => skipped.map (fun b => (a,b,0))) ++
  digits.flatMap (fun a => [(a,skipped.headD a,1),(a,a,1),(skipped.headD a,a,2)])

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  unless Receipts.Listener.onProgram p && Shallow.checked p do bad "source guard"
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
  let some plan := Reader.Limit.Decision.decode head.tail | bad "decision"
  let some child := p.fns[15]? | bad "empty_stats"
  let some stats := child.body | bad "Stats body"
  let some init := Raw.beginAt Raw.machine p 15 | bad "Stats control"
  let some host := p.fns[27]? | bad "listen"
  let extra := {p with fns := p.fns ++ [{host with body := some code}]}
  unless verified extra && !Shallow.checked extra do bad "host body"
  for n in [1,2,3] do
    let wrong := {f with body := some (source.set n stmt)}
    if Shallow.checked {p with fns := p.fns.set 10 wrong} then bad "edited call or copy"
  let mut cutsFirst := 0
  let mut cutsSecond := 0
  let mut exits := 0
  let mut starts := 0
  let mut pairCount := 0
  for (left,right,which) in readerPairs do
    pairCount := pairCount+1
    for fd in [(-1 : Int),9223372036854775807] do
      let a := {root with budget := ⟨1024,2⟩,fuel := 1024,next := 23}
      let rs := envTape left right fd
      let oracle := fun i => (i % 2 == 0) != (fd < 0)
      let req := HostReserve.VC.actual a oracle rs
      let b : Raw.Budget := ⟨512,2⟩
      let .success first := drive Raw.machine (Machine.engine obs) p g b 512 c
        (Reader.initial (Shallow.tall req) g b) | bad "port run"
      let r : Reader.Sample obs := ⟨f,g,t,stmt.site,stmt.span,rest,code,b,512,first⟩
      let env := first.memory
      let next := Calls.boot h 9 (fresh h) b env.calls.input
      let .success second := drive Raw.machine (Machine.engine obs) p h b 512 z
        ⟨next,env.world,env.tape⟩ | bad "limit run"
      let x : Reader.Limit.Second obs := ⟨head,h,body,512,512,second⟩
      let full := Entry.Dispatch.start p req
      let whereAt := Shallow.location p req r x
      unless Shallow.available p req r x == (which == 0) do bad "reader frame guard"
      if which != 0 then
        let some (site,ticks) := whereAt | bad "missing frame"
        let .ordinary (.rejected .limit pos used) := full | bad "nested call"
        unless site == 12 && site == pos && ticks == used do bad "cut location"
        if which == 1 then
          unless ticks ≤ 1+first.state.ticks do bad "first call"
          cutsFirst := cutsFirst+1
        else
          unless ticks > 1+first.state.ticks do bad "second call"
          cutsSecond := cutsSecond+1
      else
        unless whereAt.isNone && first.value == number 7007 .U16 &&
            second.value == number 0 .U64 && descriptor x 7007 == fd do bad "reader defaults"
        if fd < 0 then
          let .ordinary (.success answer) := full | bad "return"
          unless answer.value == number 1 .U8 && answer.memory.host.calls.room == 1 &&
              answer.memory.host.world.history.length == 3 do bad "diagnostic"
          exits := exits+1
        else
          let .success out := drive Raw.machine (Machine.engine obs) p child
            (statsBudget r) 3 init (startStats r x child) | bad "Stats execution"
          let y : Trial obs := ⟨child,stats,out⟩
          unless Shallow.permits p req r x plan y do bad "handoff guard"
          let .handoff actual := full | bad "handoff"
          let wanted := Shallow.startNode req r x plan 7007 y
          unless actual.data.host.calls.room == 1 && wanted.data.host.calls.room == 1 &&
              actual.data.host.world.history.length == 3 &&
              actual.ctrl.ticks == wanted.ctrl.ticks &&
              (CellStep.store actual).locals == (CellStep.store wanted).locals &&
              (CellStep.store actual).locals[1]? == some (number 7007 .U16) &&
              (CellStep.store actual).locals[3]? == some (number 0 .U64) do bad "copies"
          let some j := Constructor.make p req.budget actual | bad "make"
          let pool := table p req.budget actual j
          let some ⟨.mutex,2,value⟩ := pool.cells.read 1 | bad "mutex"
          let some (.live 10 resumed) := pool.tasks.read 1 | bad "live task"
          let some (.mutex 1) := resumed.aux 8 | bad "handle"
          unless value == EchoLock.stats 0 0 && resumed.data.host.calls.room == 1 &&
              resumed.data.next == 23 do bad "registered"
          starts := starts+1
  unless (pairCount,cutsFirst,cutsSecond,exits,starts) == (46,40,20,16,16) do bad "counts"
  IO.println "Echo depth two 46 environment pairs, 40 first and 20 second reader cuts at exact sites and ticks, 16 returns and 16 fresh mutexes. Rejected 4 source changes."
