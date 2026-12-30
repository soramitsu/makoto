import HostTaskReplySource

/-! Recover the exact PC after the five instructions of a
    successful launch. The tail check is on the input window.
    No postcondition of the return routine is assumed. -/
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
variable {m : Marks} {wt : Raw.Window} {rest : Raw.Spine Raw.Window} {s : Stmt}
    {stage done : Post.Config}

theorem initial (read : source q = true) (atStart : atLoop q 10 q.ctrl.ticks = true) :
    ∃ body l outer m, Tail body l outer m ∧ q.ctrl = cursor body l outer 10 q.ctrl.ticks := by
  have site := atStart
  simp only [atLoop,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,Bool.not_eq_true'] at site
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨fid,saved⟩,unlock⟩,waited⟩,_⟩,_⟩,_⟩,_⟩,_⟩,stack⟩ := site
  split at stack <;> try contradiction
  rename_i w l outer shape
  simp only [Bool.and_eq_true,beq_iff_eq] at stack
  obtain ⟨⟨pc,idx⟩,endPC⟩ := stack
  simp only [source,shape,Option.isSome_iff_exists] at read
  obtain ⟨m,hit⟩ := read
  refine ⟨w.body,l,outer,m,decoded hit idx endPC,?_⟩
  have eq : w = ⟨w.body,10⟩ := by rw [← pc]
  rw [eq] at shape
  have ctrl : q.ctrl =
      ⟨⟨q.ctrl.live.fid,q.ctrl.live.stack,q.ctrl.live.waited,q.ctrl.live.unlock⟩,
        q.ctrl.saved,q.ctrl.ticks⟩ := rfl
  exact ctrl.trans (by rw [fid,shape,unlock,waited,saved];rfl)

theorem arrived (hit : send p b worker q = some (u,c)) (ok : checked p = true)
    (read : source q = true) :
    ∃ body l outer m, Tail body l outer m ∧ u.ctrl = cursor body l outer 15 u.ctrl.ticks := by
  have launch := sent hit
  simp only [send,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at hit
  obtain ⟨body,l,outer,m,shape,ctrl⟩ := initial read hit.choose_spec.1.1.2
  have rest := proceed launch.code (Bool.and_eq_true_iff.mp ok).2 ctrl
  exact ⟨body,l,outer,m,shape,by rw [launch.elapsed];exact rest⟩

theorem startPC (shape : Tail body l outer m) (atSite : u.ctrl = cursor body l outer 15 n)
    (j : Post.Task) :
    place Raw.machine (Mutex.Accept.back u j).ctrl.live.stack = 55 ∧ Constructor.current (Mutex.Accept.back u j) = none := by
  simp only [Mutex.Accept.back,atSite,cursor,Constructor.current,place,Raw.machine,Raw.advance,
    shape.first,Option.map_some]
  exact ⟨rfl,rfl⟩

#print axioms initial
#print axioms arrived
#print axioms startPC
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
