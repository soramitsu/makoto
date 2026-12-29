import HostTaskPositiveClose

/-! The descriptor comes from slot 5. Replay the actual close call
    against the admitted tape at that descriptor, for either a successful
    or a failed close. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q v w u : Start}
    {xs : List Nat} {n : Nat} {x : Int}
variable {t r g : Start} {a : Limit}

def reply (r : Start) (a : Limit) : HostBox.Memory emptyObs :=
  let s := EchoReceive.put (store r) 44 (number (answerAt r a) .I64)
  let h := EchoParent.action r.data.host.calls s
    (Host.charge (Worker.Joint.Listener.net a.fd).call.op r.data.host.world)
    (Machine.tail r.data.host.tape)
  {r.data with host := h}

structure Issued (p : Schema.Program) (f : Func) (r : Start) (a : Limit) : Prop where
  active : Positive.active r = true
  kept : same r a = true
  done : (store r).locals[24]? = some (bit true)
  locate : ∃ w tail loc next, r.ctrl.live.stack = .block w :: tail ∧
    Raw.machine.fetch w = some (⟨Worker.Joint.Listener.close,65,loc⟩,next)
  call : HostLive.prepare p f (store r) Worker.Joint.Listener.close =
    some (Worker.Joint.Listener.net a.fd)
  effect : ∀ o, effectAt Raw.machine (generic o) p f r.data r.ctrl.live.stack =
    .ok {data := reply r a}

theorem issuing (fn : p.fns[10]? = some f) (socket : Raw.Data.inRange .I64 a.fd = true)
    (ok : readyClose p f r a = true) : Issued p f r a := by
  simp only [readyClose,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨on,held⟩,site⟩,flag⟩,free⟩,checks⟩,layout⟩,_⟩,reserve⟩,box⟩ := ok
  have call := Worker.Joint.Listener.ready (Bool.and_eq_true_iff.mp layout).1
    (untouched held).2.2.1 socket free checks
  have who : EchoParent.Caller p f r.data.host.calls := by
    simp only [active,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at on
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,id⟩,_⟩,_⟩,views⟩,_⟩,_⟩,_⟩,_⟩ := on
    exact ⟨fn,id,views⟩
  have step := EchoParent.hostStep who call rfl checks r.data.host.world r.data.host.tape
  change Machine.perform p r.data.host Worker.Joint.Listener.close =
    .ok {data := (reply r a).host} at step
  unfold found at site
  split at site <;> try contradiction
  rename_i w tail stack
  split at site <;> try contradiction
  rename_i loc next read
  refine ⟨on,held,flag,⟨w,tail,loc,next,stack,read⟩,call,?_⟩
  intro o
  change Raw.machine.fetch w = some (⟨Worker.Joint.Listener.close,65,loc⟩,next) at read
  simp only [effectAt,stack,read,generic,HostReserve.engine,HostReserve.perform,reserve,
    Bool.false_eq_true,if_false,HostBox.perform,box,step]
  rfl

theorem Issued.ran (h : Issued p f r a) (ok : runPathAt b p f [65] r = some t) :
    t.data = reply r a ∧ t.aux = r.aux ∧ vacant t.data = true := by
  rw [runPathAt,h.effect grant] at ok
  simp only [runPathAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,⟨⟨vac,_⟩,_⟩,rfl⟩ := ok
  exact ⟨rfl,rfl,vac⟩

#print axioms issuing
#print axioms Issued.ran

end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
