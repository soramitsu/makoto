import HostTaskReplyResult

/-! At either scheduling outcome the installed return handler
    decodes the option and takes the checked four-tick path on the
    current clock. The detached child ID may be arbitrary. -/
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

structure Resumed (p : Schema.Program) (b : Raw.Budget) (u : Start)
    (j : Post.Task) (v : Start) : Prop where
  site : place Raw.machine (Mutex.Accept.back u j).ctrl.live.stack = 55
  result : resume p b (Mutex.Accept.back u j) = some (j,v)
  reply : Returned p b (Mutex.Accept.back u j) j v
  paid : v.ctrl.ticks = u.ctrl.ticks+4
  slots : v.aux = (if j.isSome then frame u else EchoDetach.failure (frame u)).slots
  state : v.data = u.data
  cursor : ∃ body l outer m, Tail body l outer m ∧
    v.ctrl = destination body l outer m j (u.ctrl.ticks+4)

theorem Resumed.refused (h : Resumed p b u none v) :
    place Raw.machine v.ctrl.live.stack = 61 ∧ v.aux 38 = some (.record 3 []) := by
  obtain ⟨_,_,_,_,_,cursor⟩ := h.cursor
  rw [cursor,h.slots]
  exact ⟨rfl,rfl⟩

theorem Resumed.granted {id : Tasks.TaskId} (h : Resumed p b u (some id) v) :
    Listener.header v = true ∧ v.aux = u.aux := by
  obtain ⟨_,_,_,_,shape,cursor⟩ := h.cursor
  refine ⟨?_,h.slots⟩
  simp [Listener.header,cursor,destination,top,atStack,shape.loop,shape.endPC]

theorem scheduled (hit : send p b worker q = some (u,c)) (ok : checked p = true)
    (read : source q = true) (free : EchoDetach.Free (frame q)) (wide : 4 ≤ slice)
    (j : Post.Task) (level minimum : Nat) (base : Mutex.Machine) (caller : Raw.Budget)
    (o : Heap.Oracle) :
    let d := OptionStep.route p level minimum slice worker base .resuming
    let a := Mutex.Accept.back u j
    ∃ v, (Constructor.machine p caller o d).dispatch a = .next v ∧
      Resumed p (time level minimum slice a) u j v := by
  intro d a
  obtain ⟨body,l,outer,m,shape,atSite⟩ := arrived hit ok read
  have clear : EchoDetach.Free (frame u) := by
    unfold frame
    rw [(sent hit).frame]
    exact free
  have paid : u.ctrl.ticks+4 ≤ (time level minimum slice a).steps :=
    Nat.le_trans (Nat.add_le_add_left wide _) (Nat.le_max_right _ _)
  have run := resultAt shape ok atSite clear paid j
  have here := (startPC shape atSite j).1
  obtain ⟨step,reply⟩ := OptionStep.resumed (worker := worker) (base := base)
    (b := caller) (o := o) here run
  exact ⟨_,step,here,run,reply,reply.time,rfl,rfl,body,l,outer,m,shape,rfl⟩

#print axioms Resumed.refused
#print axioms Resumed.granted
#print axioms scheduled
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
