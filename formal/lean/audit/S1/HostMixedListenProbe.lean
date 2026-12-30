import HostMixedWrapReady

/-! Run actual host tapes at both sides of the caller's fuel and tick
    boundaries. Compare the exit and the first two scheduler states to the
    ones obtained from the two readers and the standalone Stats run. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup
open Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo listener " ++ msg))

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

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  unless Receipts.Listener.onProgram p && Reader.Limit.Decision.FirstWrap.checked p do bad "source guard"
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
  let some maker := p.fns[24]? | bad "mutex"
  for pc in [5,6,7,8,9] do
    let wrong := {f with body := some (source.set pc stmt)}
    if Reader.Limit.Decision.verified {p with fns := p.fns.set 10 wrong} then bad "edited caller"
  let some dst := f.locals[8]? | bad "destination"
  let badType := {f with locals := f.locals.set 8 {dst with ty := .Bool}}
  let edits := [(10,badType),(10,{f with ret := .Bool}),(15,{child with body := none}),
    (24,{maker with intrinsic := none})]
  for (i,wrong) in edits do
    if Reader.Limit.Decision.verified {p with fns := p.fns.set i wrong} then
      bad "edited declaration"
  let mut exits := 0
  let some wrap := p.fns[34]? | bad "missing wrapper"
  let noWrap := {p with fns := p.fns.set 34 {wrap with intrinsic := none}}
  let noCall := {p with fns := p.fns.set 10 {f with body := some (source.set 10 stmt)}}
  for changed in [noWrap,noCall] do
    if Reader.Limit.Decision.FirstWrap.checked changed then bad "changed wrapper"
  let mut issuedCount := 0
  let mut short := 0
  let mut handled := 0
  let mut cuts := 0
  for (left,port) in leftCases do
    for (right,limit) in rightCases do
      for (depth,fd) in [(3,(-4095 : Int)),(8,-1),(3,1),(8,9223372036854775807)] do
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
        unless Reader.Limit.Decision.descriptor x port == fd do bad "listener status"
        let .success out := drive Raw.machine (Machine.engine obs) p child
          (Reader.Limit.Decision.statsBudget r) 3 init
          (Reader.Limit.Decision.startStats r x child) | bad "Stats execution"
        let y : Reader.Limit.Decision.Trial obs := ⟨child,stats,out⟩
        let ctrl := Reader.Limit.Decision.position r x plan y
        let need := Reader.Limit.cost r x + (if fd < 0 then 7 else Reader.Limit.Decision.cost y+1)
        let ticks := if fd < 0 then (Reader.Limit.listener r x).ticks+7 else ctrl.ticks+1
        for (fuel,steps) in [(need-1,ticks),(need,ticks-1),(need,ticks),(need+31,ticks+29)] do
          let input := Offset.Ceiling.budgets a fuel steps
          let req := HostReserve.VC.actual input oracle rs
          let full := Entry.Dispatch.start p req
          if fuel < need || steps < ticks then
            let .ordinary (.rejected .limit _ _) := full | bad "clock"
            cuts := cuts+1
          else if fd < 0 then
            let .ordinary (.success answer) := full | bad "return"
            let expected := Reader.Limit.Decision.memory req r x port
            unless answer.value == number 1 .U8 && answer.state.ticks == ticks &&
                answer.memory.host.world.history.length == 3 && answer.memory.next == 23 &&
                answer.memory.stock.length == fuel &&
                answer.memory.host.calls.live.store.locals == expected.host.calls.live.store.locals do
              bad "diagnostic state"
            exits := exits+1
          else
            let .handoff actual := full | bad "handoff"
            let before := Reader.Limit.Decision.node req r x plan port y
            unless Raw.Full.place Raw.machine actual.ctrl.live.stack == 12 &&
                actual.ctrl.ticks == before.ctrl.ticks && actual.data.host.world.history.length == 3 &&
                actual.data.next == 23 && actual.data.stock.length == fuel &&
                (CellStep.store actual).locals == (CellStep.store before).locals do
              bad "handoff state"
            let some j := Constructor.make p req.budget actual | bad "make"
            unless j.atSite.fid == 24 && j.atSite.dst == 8 &&
                j.rest.locals[7]? == some Raw.Full.empty do bad "move"
            let pool := Reader.Limit.Decision.table p req.budget actual j
            let some ⟨.mutex,2,value⟩ := pool.cells.read 1 | bad "mutex"
            let some (.live 10 resumed) := pool.tasks.read 1 | bad "live task"
            let some (.mutex 1) := resumed.aux 8 | bad "handle"
            unless value == EchoLock.stats 0 0 && pool.cells.next == 2 &&
                resumed.ctrl.ticks == ticks && resumed.data.next == 23 &&
                (CellStep.store resumed).locals[8]? == some Raw.Full.empty do bad "registered"
            issuedCount := issuedCount+1
            if steps == ticks then
              if (Constructor.wrapper p req.budget resumed).isSome then bad "unfunded wrapper"
              let same := Reader.Limit.Decision.FirstWrap.resume p req actual j
              let some (.live 10 earlier) := same.tasks.read 1 | bad "short parent"
              unless earlier.ctrl.ticks == ticks && earlier.data.next == 23 do bad "short advance"
              short := short+1
            else
              for grant in [false,true] do
                let o := fun i => if i == 23 then grant else !grant
                let run := Constructor.machine p req.budget o
                  {dispatch := fun _ => .fault .invalid,wrap := fun _ => AtomicWords.add}
                let some turn := Tasks.Selection.select run pool 1 {grant := !grant}
                  | bad "wrapper dispatch"
                let expected := Reader.Limit.Decision.FirstWrap.resume p {req with oracle := o} actual j
                for result in [turn,expected] do
                  let some (.live 10 u) := result.tasks.read 1 | bad "wrapper continuation"
                  let some (.optional got) := u.aux 9 | bad "wrapper output"
                  match got with
                  | some (.shared (.mutex 1)) => unless grant do bad "unexpected grant"
                  | none => if grant then bad "missing grant"
                  | _ => bad "wrong shared handle"
                  let some ⟨.mutex,2,heldValue⟩ := result.cells.read 1 | bad "lost cell"
                  unless heldValue == value && result.cells.next == 2 && u.data.next == 24 &&
                      (u.aux 8).isNone && u.ctrl.ticks == ticks+1 &&
                      u.data.stock == resumed.data.stock &&
                      u.data.host.world.history.length == 3 do bad "wrapper state"
                handled := handled+1
  unless (cuts,exits,issuedCount,short,handled) == (72,36,36,18,36) do bad "counts"
  IO.println "Echo listener 9 environment pairs and 4 descriptors, 72 clock cuts, 36 diagnostic returns and 36 fresh mutexes. Rejected 11 source changes."
  IO.println "Echo checked 18 unfunded wrappers and 36 allocation outcomes."
