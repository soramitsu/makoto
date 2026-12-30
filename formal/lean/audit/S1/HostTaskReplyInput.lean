import HostTaskReplyStatus

/-! These extra checks read the pre-launch state. They never query
    the host or run the return handler. Send supplies the remaining
    call-frame facts, which survive the four local instructions. -/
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
variable {f g : Func} {x : Int} {a : Mem} {m : Marks} {s : Store} {t : Host.State}

def inspect (p : Schema.Program) (q : Start) : Option (Func × Int) := do
  guard (EchoCounter.accepts p && Cycle.vacantWord q && writable (store q) &&
    (store q).locals[38]? == some Raw.Full.empty)
  let some (.shared (.atomic 2)) := q.aux 17 | none
  let (f,⟨.NetClose,40,28,[.scalar .I64 x],none,[]⟩) ←
    Machine.check p q.data.host.calls close | none
  guard (signedSlot f)
  return (f,x)

structure Prepared (p : Schema.Program) (f : Func) (v : Start) (x : Int) : Prop where
  who : v.data.host.calls.live.fid = 10
  views : v.data.host.calls.live.views = []
  vacant : Mutex.Accept.vacant v.data = true
  shape : Calls.shape p v.data.host.calls = true
  counter : EchoCounter.accepts p = true
  free : Cycle.vacantWord v = true
  room : writable (store v) = true
  blank : (store v).locals[38]? = some Raw.Full.empty
  held : v.aux 17 = some (.shared (.atomic 2))
  call : Machine.check p v.data.host.calls close = some (f,socket x)
  signed : signedSlot f = true

theorem before (hit : send p b worker q = some (u,c)) :
    q.data.host.calls.live.fid = 10 ∧ q.data.host.calls.live.views = [] ∧
    vacant q.data = true ∧ Calls.shape p q.data.host.calls = true := by
  simp only [send,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at hit
  obtain ⟨_,⟨⟨_,loop⟩,clear⟩,_,path,_⟩ := hit
  simp only [atLoop,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at loop
  simp only [EchoShared.launch,route,Option.bind_eq_bind,Option.bind_eq_some_iff] at path
  exact ⟨loop.1.1.1.1.2,loop.1.1.2,clear,(stepped path.choose_spec.1).2.1⟩

theorem input (hit : send p b worker q = some (u,c)) (read : inspect p q = some (f,x)) :
    Prepared p f q x := by
  obtain ⟨who,views,clear,shape⟩ := before hit
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq] at read
  obtain ⟨_,⟨⟨⟨checks,free⟩,room⟩,blank⟩,read⟩ := read
  split at read <;> try contradiction
  obtain ⟨_,call,read⟩ := Option.bind_eq_some_iff.mp read
  split at read <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at read
  obtain ⟨_,signed,rfl,rfl⟩ := read
  exact ⟨who,views,clear,shape,checks,free,room,blank,by assumption,call,signed⟩

theorem prepared {lim : Raw.Budget} (hit : send p b worker q = some (u,c))
    (read : inspect p q = some (f,x)) (h : Resumed p lim u none v) : Prepared p f v x := by
  have guard := input hit read
  have data := h.state.trans (sent hit).memory
  have slots : v.aux = setSlot q.aux 38 (some (.record 3 [])) := by
    rw [h.slots,frame,(sent hit).frame]
    rfl
  have free : Cycle.vacantWord v = true := by
    unfold Cycle.vacantWord store
    rw [data,slots]
    exact guard.free
  exact ⟨by rw [data];exact guard.who,by rw [data];exact guard.views,
    by rw [data];exact guard.vacant,by rw [data];exact guard.shape,guard.counter,free,
    by unfold store;rw [data];exact guard.room,by unfold store;rw [data];exact guard.blank,
    by rw [slots];exact guard.held,by rw [data];exact guard.call,guard.signed⟩

#print axioms before
#print axioms input
#print axioms prepared
end Refusal
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
