import HostTypedFollow
import HostMixedShutdownPassageGrantWatch

/-! The main frame keeps handles in the auxiliary slots. Its ordinary
    locals own no names. Retired names stay in the ledger even in a
    state with no live ordinary owners. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs)
namespace Parent

variable {p : Schema.Program} {f : Func} {body : Raw.Block} {l : Raw.Loop}
    {fd : Int} {cap n : Nat} {v w : Mutex.Start} {c : Raw.Config Raw.Window}
    {s : Store} {worker : Raw.Budget} {m : Mutex.Machine}

structure Ledger (p : Schema.Program) (f : Func) (v : Mutex.Start)
    (fd : Int) (cap : Nat) : Prop where
  main : p.fns[10]? = some f
  current : v.data.host.calls.live.fid = 10
  saved : v.data.host.calls.saved = []
  links : v.data.host.calls.live.back = []
  views : v.data.host.calls.live.views = []
  typed : Calls.shape p v.data.host.calls = true
  empty : Calls.engine.owned v.data.host.calls = []
  books : Calls.engine.books v.data.host.calls = (store v).retired
  loans : (store v).tickets = []
  values : (store v).locals[3]? = some (number cap .U64) ∧
    (store v).locals[5]? = some (number fd .I64)
  reserved : (store v).locals[12]? = some Raw.Full.empty ∧
    (store v).locals[17]? = some Raw.Full.empty

theorem frame (base : Frame p f {v with aux := Mutex.Accept.fixed})
    (localState : Local p f (store v) fd cap) : Ledger p f v fd cap := by
  have source : EchoParent.Caller p f v.data.host.calls := base.caller
  have suspended : v.data.host.calls.saved = [] := base.saved
  have shape : Calls.shape p v.data.host.calls = true := by
    simp only [Calls.shape,Calls.State.acts,suspended,List.all_cons,source.active,source.fn]
    exact Bool.and_eq_true_iff.mpr ⟨localState.shape,rfl⟩
  have free : Calls.engine.owned v.data.host.calls = [] := by
    change v.data.host.calls.acts.flatMap Calls.Act.ids = []
    simp only [Calls.State.acts,suspended,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Calls.Act.ids]
    exact Calls.seenNone (fun i val hit _ => localState.owners i val hit)
  refine ⟨source.fn,source.active,suspended,base.back,source.views,shape,free,?_,
    localState.tickets,⟨localState.limit,localState.listener⟩,localState.mutex,localState.counter⟩
  rw [Raw.Full.Engine.books,free,List.append_nil]
  change (v.data.host.calls.acts.flatMap fun a => a.store.retired) = _
  simp [Calls.State.acts,suspended,store]

theorem moved (base : Frame p f v) (localState : Local p f s fd cap) :
    Ledger p f (Mutex.movedTo v c s) fd cap := by
  apply frame _ localState
  exact ⟨⟨base.caller.fn,base.caller.active,base.caller.views⟩,base.saved,base.back,rfl⟩

theorem header (atLoop : InLoop p f body l fd cap v) : Ledger p f v fd cap := by
  obtain ⟨q,t,_,_,base,live,rfl⟩ := atLoop
  exact moved base live.toLocal

theorem resumed (back : Next p f body l fd cap n v) : Ledger p f v fd cap :=
  frame back.base back.live.toLocal

#print axioms frame
#print axioms moved
#print axioms header
#print axioms resumed
end Parent
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
