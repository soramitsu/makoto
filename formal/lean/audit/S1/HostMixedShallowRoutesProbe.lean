import HostMixedShallowResidual

/-! Follow both installed depth-two forks on short and delayed
    configuration reads. A reader needing a third frame must still
    fail before the first allocation. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Alone
open Coverage.Transcript.Startup.Reader.Limit.Decision
open FirstWrap.Counter.Capacity
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo two-frame routing " ++ msg))

private def tape (a b : Int) (retry : Nat) : Machine.Tape emptyObs := fun n site =>
  let r : Host.Reply := if n < 2 then ⟨if n == 0 then a else b,List.replicate 8 53⟩
    else if n == 2 then ⟨1,[]⟩
    else if n < retry+3 then ⟨-1,[]⟩ else ⟨42,[]⟩
  if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs site.call site.initial

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  unless Minimum.checked p && Shallow.Wrap.checked p && FirstWrap.Counter.Capacity.ready p
    do bad "source"
  let input := {root with budget := ⟨400,2⟩,fuel := 512,next := 23}
  for (a,b) in [(1,0),(0,1),(5,5)] do
    let req := HostReserve.VC.actual input grant (tape a b 0)
    let .ordinary (.rejected .limit 12 _) := Entry.Dispatch.start p req | bad "reader cutoff"
    let .handoff _ := Entry.Dispatch.start p (Shallow.tall req) | bad "tall reader"
  let mut denied := 0
  let mut sockets := 0
  let mut replies := 0
  for (a,b) in [(0,0),(-4095,6),(6,9223372036854775807)] do
    for retry in [0,1,4,12] do
      let req := HostReserve.VC.actual input grant (tape a b retry)
      let .handoff v := Entry.Dispatch.start p req | bad "reader"
      let worker : Budget := ⟨106,4⟩
      let service := Clock.renew p req 57 20 worker
      let m := Response.control p 2 57 20 worker req.budget grant service
      let .one (.running t) := start m v 6 | bad "registration"
      let some (.live 10 parent) := t.tasks.read 1 | bad "parent"
      unless parent.ctrl.ticks ≥ 38 && parent.data.host.calls.room == 1 &&
          (store parent).locals[3]? == some (number 0 .U64) &&
          (Listener.Configured.openAt p 2 parent).isNone do bad "initial state"
      for i in [:retry+1] do
        let .one (.running pool) := start m v (7+i) | bad "read"
        let some (.live 10 u) := pool.tasks.read 1 | bad "reply"
        unless u.data.host.calls.room == 1 && u.data.next == 25 &&
            u.data.host.world.history.length == 4+i && pool.cells.next == 3 &&
            Listener.header u == (i < retry) && Mutex.Accept.sharedCopy u == (i == retry)
          do bad "reply state"
        replies := replies+1
      let .fork no yes := start m v (8+retry) | bad "fork"
      for pool in [no,yes] do
        let some (.live 10 u) := pool.tasks.read 1 | bad "fork parent"
        unless u.data.host.calls.room == 1 && u.data.next == 25 &&
            Tasks.Selection.readCell pool 2 .atomic 3 == some (EchoCounter.word 0)
          do bad "fork state"
      unless (no.tasks.read 2).isNone do bad "unexpected worker"
      denied := denied+1
      let some (.live 14 w) := yes.tasks.read 2 | bad "worker"
      unless (store w).locals[0]? == some (number 42 .I64) && w.ctrl.ticks == 0 do bad "capture"
      sockets := sockets+1
  unless (denied,sockets,replies) == (12,12,63) do bad "counts"
  IO.println "Echo depth two checked 51 retries, 12 accepted sockets and 24 fork outcomes. Rejected 3 third-frame reads."
