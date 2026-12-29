import HostTaskVariableDetach

/-! Check the complete option conversion, detach on success and error
    record on refusal, against the resumed cursor and its own clock. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Mutex (Start generic)
open Mutex.Accept
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {q u c : Start} {xs : List Nat} {x : Int} {again : Bool}
    {m : Mutex.Machine} {o : Heap.Oracle}

variable {j : Post.Task}

def resume (p : Schema.Program) (b : Raw.Budget) (q : Start) :
    Option (Post.Task × Start) := do
  guard (q.ctrl.live.fid == 10 && (Constructor.current q).isNone)
  let j ← optionAt q
  let e ← Post.walk p b j (Post.before j ++ Post.later j) q.ctrl
  guard (Post.finished j e && e.ticks == q.ctrl.ticks + 4 && decide (e.ticks ≤ b.steps))
  let (id,t) ← EchoDetach.run p (Post.working q j)
  guard (id == j && t.grants.workers.isEmpty)
  return (j,⟨e,q.data,t.slots⟩)

structure Returned (p : Schema.Program) (b : Raw.Budget)
    (q : Start) (j : Post.Task) (u : Start) : Prop where
  entry : q.ctrl.live.fid = 10
  clear : Constructor.current q = none
  answer : optionAt q = some j
  path : Post.Trace p b j (Post.before j ++ Post.later j) q.ctrl u.ctrl
  dest : Post.finished j u.ctrl = true
  time : u.ctrl.ticks = q.ctrl.ticks + 4
  paid : u.ctrl.ticks ≤ b.steps
  kept : u.data = q.data
  released : ∃ t, EchoDetach.run p (Post.working q j) = some (j,t) ∧
    t.grants.workers = [] ∧ u.aux = t.slots

theorem returned (hit : resume p b q = some (j,u)) : Returned p b q j u := by
  simp only [resume,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none,Prod.exists,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,decide_eq_true_eq,List.isEmpty_iff] at hit
  obtain ⟨_,⟨fid,clear⟩,_,answer,e,path,_,⟨⟨atEnd,cost⟩,paid⟩,_,t,ran,_,⟨rfl,gone⟩,rfl,rfl⟩ := hit
  exact ⟨fid,clear,answer,Post.traced path,atEnd,cost,paid,rfl,t,ran,gone,rfl⟩

theorem exactReply {id : Post.Task} (hit : resume p b (Mutex.Accept.back q id) = some (j,u))
    (checked : EchoDetach.check p = true) (available : EchoDetach.Free (frame q)) :
    j = id ∧ u.aux = (if id.isSome then frame q else EchoDetach.failure (frame q)).slots ∧
    u.data = q.data ∧ u.ctrl.ticks = q.ctrl.ticks + 4 := by
  have h := returned hit
  have eq := Option.some.inj (h.answer.symm.trans (optionBack q id))
  subst j
  obtain ⟨t,ran,_,slots⟩ := h.released
  rw [(consumed checked available id).1] at ran
  cases ran
  exact ⟨rfl,slots,h.kept,h.time⟩

theorem noResume (other : q.ctrl.live.fid ≠ 10) : resume p b q = none := by
  simp [resume,other,guard]


#print axioms returned
#print axioms exactReply
#print axioms noResume
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
