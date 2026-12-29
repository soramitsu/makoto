import HostCellDecisionExit

/-! Classify the terminal states all the way through the second
    return for a nonpositive first read. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Choices
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {o : Heap.Oracle} {s : Chain} {k : Nat}
    {a u : Table} {z w child launch : Start} {b : Goal.EchoStart.Body} {g : Func}
    {accept deny : Post.Config} {out : Choices.State}

theorem Response.ending [Goal.Meaning] (result : Response p b w a u)
    (checked : Checked p s launch z child g deny accept)
    (one : o 0 = true) (two : o 1 = true)
    (d : Child.Dispatch p g b z root.budget cells 1 0 child w)
    {sp : Span} (worker : Goal.EchoStart.Worker p g b sp)
    (stage : Stage (incoming s o launch) z child w deny accept a k)
    (live : a.tasks.read 2 = some (.live 14 w))
    (no : (WorkerTurn.first w).status ≤ 0) : Ending (host p o) u := by
  obtain ⟨header,input⟩ := checked.inspect
  obtain ⟨_,_,launchFn⟩ := checked.launchFn
  obtain ⟨_,yes⟩ := checked.granted
  obtain ⟨_,_,_,close⟩ := checked.close
  cases Option.some.inj (close.body.symm.trans worker.body)
  have h := Accept.scheduled input launchFn one two
  have post := (Post.fromSpawn h true yes).1
  have move : (legacy p o).dispatch (back z (some 2)) = .next (held z true accept) :=
    post.dispatch h.callerId h.memory
  have done : (host p o).dispatch (held z true accept) = .fault .limit :=
    cutoff (z := z) post.path
  have wait : Waiting (host p o) (back z (some 2)) :=
    .inr ⟨_,by simp [host,Choices.machine,move,Choices.route],done⟩
  have ne : child ≠ w := by
    intro eq
    have before : child.data.host.calls.live.fid = 14 := by rw [d.caller]
    rw [eq,d.service] at before
    contradiction
  have pair : ∃ q, Choices.Pair a q w ∧ Waiting (host p o) q := by
    have start := (incomingOnly (s := s) (o := o) (a := launch)).fork rfl z child
    cases stage with
    | fork | refused | closed =>
      change none = some (.live 14 w : Tasks.Thread Start Raw.Full.Value) at live
      contradiction
    | granted | parentFirst =>
      change some (.live 14 child : Tasks.Thread Start Raw.Full.Value) = some (.live 14 w) at live
      cases live
      contradiction
    | childFirst => exact ⟨_,start.right w,wait⟩
    | together => exact ⟨_,(start.left _).right w,.inl done⟩
  obtain ⟨q,frame,wait⟩ := pair
  rw [Response,if_neg (by omega)] at result
  obtain ⟨t,_,healthy,_,rfl⟩ := result
  let v := WorkerTurn.continuation w b t 35 (EchoCounter.word 0)
  have terminal := WorkerTurn.ready d worker close checked.accepted healthy
    (by decide : Raw.Data.inRange .U64 0 = true)
  have dispatch : (host p o).dispatch v = .ret Raw.Full.unit := by
    rw [host,WorkerTurn.responds (q := v) d.held.2 rfl rfl,WorkerTurn.handle]
    change WorkerTurn.quietExit p v = _ at terminal
    simp [terminal,show v.ctrl.ticks = 20 from rfl]
  exact ⟨⟨q,(frame.right v).parent,wait⟩,.inr ⟨v,rfl,dispatch⟩,(frame.right v).vacant⟩

/-- Complete finite terminal classification under an explicit condition on
    the tape stored in the checked spawn state. A completed worker still
    leaves the parent runnable until its cutoff. -/
theorem terminals [Goal.Meaning] (checked : Checked p s launch z child g deny accept)
    (no : (WorkerTurn.first z).status ≤ 0)
    (path : Tasks.Reachable (host p o) (.running s.firstPool) out) (last : Stopped (host p o) out) :
    out = if o 0 && o 1 then .fault .limit else .exit (number 2 .U8) := by
  obtain ⟨n,trace,ids,_,run,final,found⟩ := terminal checked path last
  unfold Outcome at found
  split at found
  · rename_i ok
    rw [if_pos ok]
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,b,w,i,a,_,d,⟨sp,worker⟩,_,_,lt,_,stage,_,_,answer⟩ := found
    rcases answer with ⟨_,_,stop,_⟩ | ⟨_,live,_,u,state,_,res,_⟩
    · exact final.symm.trans stop
    · have reply : (WorkerTurn.first w).status ≤ 0 := by
        unfold WorkerTurn.first
        rw [d.stable.2.2.1]
        exact no
      have ready := res.ending checked one two d worker stage live reply
      have suffix := run.after lt
      rw [state,final] at suffix
      have left := ready.later suffix
      cases out with
      | running r =>
        obtain ⟨_,more⟩ := Ending.progress left
        exact False.elim (last _ more)
      | exit => contradiction
      | fault f => exact congrArg Tasks.State.fault left
  · rename_i bad
    rw [if_neg bad]
    exact final.symm.trans found.2

#print axioms Response.ending
#print axioms terminals
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
