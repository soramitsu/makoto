import EchoTurnCycle
import EchoHandoffLeave
import EchoCloseLiveWake

/-! A returning round has all live inputs for the suffix. The old
    atomic value is supplied by the scheduler. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Turn
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s t mid : Store} {m : Calls.State} {obs : Machine.Obs}
    {fd parent : Int} {n u fuel : Nat} {xs : List Int} {b : Budget} {base : Meaning}
    {w z : IOState obs} {out : EchoBuffer.Result (IOState obs)}

variable {d : Code}

theorem Ready.live (ready : Ready d s fd parent xs u n) (site : Site p d) :
    EchoClose.Live s fd parent :=
  ⟨ready.round.socket,ready.round.signed,ready.saved,ready.vacant,(site.ticket ready.types).2,
    ready.width,ready.round.owners⟩

theorem Ready.leave (ready : Ready d s fd parent xs u n) (exit : EchoHandoff.Closing s t) :
    EchoClose.Live t fd parent :=
  ⟨exit.socket.trans ready.round.socket,ready.round.signed,exit.parent.trans ready.saved,exit.open33,
    exit.tickets,by rw [exit.width]; exact ready.width,exit.free.owners⟩

def Test (p : Schema.Program) (m : Calls.State) (s : Store) (w : IOState obs) (n : Nat) : Prop :=
  let old : Machine.Memory obs := ⟨Machine.put m s,w.world,w.tape⟩
  let new : Machine.Memory obs := ⟨Machine.put m (EchoStart.guarded s n),w.world,w.tape⟩
  Machine.perform p old (.Let 7 EchoStart.check) = .ok {data := new} ∧
    (Machine.engine obs).branch new (.Copy 7) =
      .ok {data := new,advice := {condition := decide (n < 1000000)}}

def Branch (p : Schema.Program) (d : Code) (m : Calls.State) (s : Store) (w : IOState obs)
    (stop : Bool) : Prop :=
  let current : Machine.Memory obs := ⟨Machine.put m s,w.world,w.tape⟩
  Machine.perform p current (EchoExit.test d.c) = .ok {data := current,advice := {condition := stop}} ∧
    (stop = true → Machine.perform p current (.Break 0) = .ok {data := current})

theorem Cycle.branch (run : Cycle d p m fd parent base b fuel s n w xs u out t mid)
    (who : EchoReceive.Caller p d.fn m) :
    Branch p d m mid out.world out.stop := by
  exact ⟨EchoReceive.ordinary who rfl (EchoExit.testStep d.fn d.c run.ended.stopped),
    fun _ => EchoReceive.ordinary who rfl
      (show Full.perform d.fn mid (.Break 0) = .ok {data := mid} from rfl)⟩

def Finish (p : Schema.Program) (d : Code) (m : Calls.State) (fd parent : Int) (t : Store)
    (w : IOState obs) : Prop :=
  let r := (w.tape 0 (EchoClose.net fd)).val
  EchoClose.Live t fd parent ∧
  Machine.perform p ⟨Machine.put m t,w.world,w.tape⟩ EchoClose.close =
    .ok {data := ⟨Machine.put m (EchoClose.closed t r.status),EchoClose.charged w.world,Machine.tail w.tape⟩} ∧
  ∀ old, Data.inRange .U64 old = true → EchoClose.LiveDone p d.fn t w.world obs r parent old

theorem Site.finish (site : Site p d) (active : m.live.fid = 7) (views : m.live.views = [])
    (live : EchoClose.Live t fd parent) (w : IOState obs) : Finish p d m fd parent t w := by
  exact ⟨live,site.exit.close.netStep live active views w.world w.tape,
    fun _ range => live.steps site.exit.close.shape (w.tape 0 (EchoClose.net fd)).property range⟩

#print axioms Cycle.branch
#print axioms Site.finish
end Makoto.S1.HostLive.StaticFlow.Worker.Turn
