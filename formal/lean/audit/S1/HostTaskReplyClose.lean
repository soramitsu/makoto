import HostTaskReplyGate

/-! At the close on a refused fork the tape supplies the actual
    answer for the accepted descriptor. Every admitted result writes
    a signed status, charges the world once and preserves typing. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
open Schema Raw.Full Mutex.Accept
open Mutex (Start)
open Constructor.Entry.Dispatch.Rules.Levels
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b worker : Raw.Budget} {q u c v : Start}
    {body : Raw.Block} {l : Raw.Loop} {outer : Raw.Window} {i n k : Nat}
    {j : Post.Task} {ops : List EchoShared.Op} {op : EchoShared.Op}
    {xs : List Nat} {level minimum slice : Nat}

namespace Refusal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Raw.Full.Goal
abbrev Mem := HostBox.Memory emptyObs
variable {f g : Func} {x : Int} {a : Mem} {m : Marks} {s : Store} {t : Host.State}

def close : StmtKind := .Call (some 40) (.Fn 28) [.Value (.Copy 27)] []

def socket (x : Int) : HostLive.Site := ⟨.NetClose,40,28,[.scalar .I64 x],none,[]⟩

def answer (a : Mem) (x : Int) :=
  Host.applyReply (socket x).call (socket x).initial (a.host.tape 0 (socket x)).val

def update (a : Mem) (i : Nat) (t : Host.State) : Mem :=
  let out := HostLive.write a.host.calls.live.store i none t
  {a with host := {a.host with calls := Machine.put a.host.calls out}}

def closed (a : Mem) (x : Int) : Mem :=
  let d := update a 40 (answer a x)
  {d with host := {d.host with world := Host.charge (socket x).call.op a.host.world, tape := Machine.tail a.host.tape}}

theorem closing (ok : Machine.check p a.host.calls close = some (f,socket x))
    (typed : Calls.shape p a.host.calls = true) :
    Machine.perform p a.host close = .ok {data := (closed a x).host} ∧
    Calls.shape p (closed a x).host.calls = true ∧
    (closed a x).host.calls.live.store.locals[40]? = some (number (answer a x).status .I64) ∧
    Ty.i64.Fits (answer a x).status ∧
    ∃ g, p.fns[28]? = some g ∧ g.body = none := by
  have prep := (Machine.checked ok).2.1
  have did : HostLive.step p f close emptyObs a.host.calls.live.store a.host.world
      (a.host.tape 0 (socket x)).val =
        some ((closed a x).host.calls.live.store,(closed a x).host.world) :=
    (HostLive.completed prep).mpr ⟨(a.host.tape 0 (socket x)).property,rfl,rfl⟩
  have wrote := HostLive.safe prep did
  obtain ⟨_,_,_,g,idx,leaf⟩ := Machine.called ok
  exact ⟨Machine.host ok did,Machine.hostShape ok did typed,wrote.store.status,
    wrote.signed,g,idx,leaf⟩

theorem history (a : Mem) (x : Int) :
    (closed a x).host.world.history.length = a.host.world.history.length + 1 := by
  change (Host.charge (HostDispatch.record .NetClose) a.host.world).history.length = _
  rw [HostDispatch.chargeRecord]
  simp only [HostDispatch.charged,List.length_append]
  rfl

#print axioms closing
#print axioms history
end Refusal
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
