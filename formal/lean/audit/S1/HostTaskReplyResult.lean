import HostTaskReplyWalk

/-! Combine the decoded control path with the actual option slot.
    The detach consumes the worker grant. On refusal its error
    record is the only change to the incoming auxiliary frame. -/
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

def destination (body : Raw.Block) (l : Raw.Loop) (outer : Raw.Window) (m : Marks)
    (j : Post.Task) (n : Nat) :=
  if j.isSome then top l outer n else pending body l outer m n

def exitNode (u : Start) (j : Post.Task) (dest : Post.Config) : Start :=
  ⟨dest,u.data,(if j.isSome then frame u else EchoDetach.failure (frame u)).slots⟩

theorem walk (shape : Tail body l outer m) (ok : checked p = true)
    (time : n+4 ≤ b.steps) (j : Post.Task) :
    let dest := destination body l outer m j (n+4)
    Post.walk p b j (Post.before j ++ Post.later j) (cursor body l outer 15 n) = some dest ∧
      Post.finished j dest = true ∧ dest.ticks = n+4 := by
  cases j with
  | none => exact ⟨failurePath shape time,rfl,rfl⟩
  | some id =>
    refine ⟨grantedPath shape ok time id,?_,rfl⟩
    simp [destination,Post.finished,top,atStack,shape.loop,shape.endPC]

theorem resultAt (shape : Tail body l outer m) (ok : checked p = true)
    (atSite : u.ctrl = cursor body l outer 15 n) (free : EchoDetach.Free (frame u))
    (time : n+4 ≤ b.steps) (j : Post.Task) :
    let dest := destination body l outer m j (n+4)
    resume p b (Mutex.Accept.back u j) = some (j,exitNode u j dest) := by
  intro dest
  obtain ⟨ran,finish,ticks⟩ := walk shape ok time j
  have clean := (startPC shape atSite j).2
  have seen : (Mutex.Accept.back u j).ctrl = cursor body l outer 15 n := atSite
  have run := (consumed (Bool.and_eq_true_iff.mp ok).1 free j).1
  have gone : (if j.isSome then frame u else EchoDetach.failure (frame u)).grants.workers.isEmpty =
      true := by split <;> rfl
  have fid : (cursor body l outer 15 n).live.fid = 10 := rfl
  have now : (cursor body l outer 15 n).ticks = n := rfl
  simp only [resume,seen,clean,optionBack,Option.isNone_none,ran,finish,ticks,fid,now,
    run,gone,beq_self_eq_true,Bool.and_self,decide_eq_true time,guard,ite_true,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rfl

#print axioms walk
#print axioms resultAt
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
