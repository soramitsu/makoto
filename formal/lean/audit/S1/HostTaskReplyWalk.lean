import HostTaskReplySteps

/-! Execute the option and result arms independently. The granted
    path detaches and reaches the loop header. Refusal builds the
    error record and leaves the close as its next instruction. -/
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

def pending (body : Raw.Block) (l : Raw.Loop) (outer : Raw.Window) (m : Marks) (n : Nat) :=
  arm body l outer 17 n (failure m) 0

theorem failurePath (shape : Tail body l outer m) (time : n+4 ≤ b.steps) :
    Post.walk p b none (Post.before none ++ Post.later none) (cursor body l outer 15 n) =
      some (pending body l outer m (n+4)) := by
  refine (step (k := 55) (mark := .enter) (done := arm body l outer 16 (n+1) (refuse m) 0)
    shape.first rfl (by omega) rfl).trans ?_
  refine (step (k := 57) (mark := .next) (done := arm body l outer 16 (n+2) (refuse m) 1)
    (s := ⟨.Let 38 (.Struct 3 []),57,m.error⟩) rfl rfl (by omega) rfl).trans ?_
  refine (step (k := 58) (mark := .next) (done := arm body l outer 16 (n+3) (refuse m) 2)
    (s := ⟨.Let 37 (.Variant 4 1 [.Copy 38]),58,m.failed⟩) rfl rfl (by omega) rfl).trans ?_
  refine (pop (body := refuse m) (i := 2) rfl).trans ?_
  exact (step (k := 59) (mark := .enter) (done := pending body l outer m (n+4))
    shape.second rfl (by omega) rfl).trans rfl

theorem grantedPath (shape : Tail body l outer m) (ok : checked p = true)
    (time : n+4 ≤ b.steps) (id : Tasks.TaskId) :
    Post.walk p b (some id) (Post.before (some id) ++ Post.later (some id))
      (cursor body l outer 15 n) = some (top l outer (n+4)) := by
  obtain ⟨f,idx,empty⟩ := ready ok
  refine (step (k := 55) (mark := .enter) (done := arm body l outer 16 (n+1) (grant m) 0)
    shape.first rfl (by omega) rfl).trans ?_
  refine (step (k := 56) (mark := .next) (done := arm body l outer 16 (n+2) (grant m) 1)
    (s := ⟨.Let 37 (.Variant 4 0 [.Move 36]),56,m.value⟩) rfl rfl (by omega) rfl).trans ?_
  refine (pop (body := grant m) (i := 1) rfl).trans ?_
  refine (step (k := 59) (mark := .enter) (done := arm body l outer 17 (n+3) (detach m) 0)
    shape.second rfl (by omega) rfl).trans ?_
  refine (step (k := 60) (mark := .next) (done := arm body l outer 17 (n+4) (detach m) 1)
    (s := ⟨.Call none (.Fn 36) [.Value (.Move 39)] [],60,m.detach⟩)
    rfl rfl (by omega) ?_).trans ?_
  · simp only [Raw.plan,Raw.invoke,idx,empty]
    rfl
  refine (pop (body := detach m) (i := 1) rfl).trans ?_
  refine (pop shape.done).trans ?_
  exact header shape.loop

#print axioms failurePath
#print axioms grantedPath
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
