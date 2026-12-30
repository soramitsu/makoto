import HostWorkerSharedAllowance
import HostCellPositiveControl

/-! At the first positive read the caller already has a saved closure.
    Follow the decoded inner loop and call under the issued allowance,
    retaining the original caller and the worker continuation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Positive (plan called)
variable {p : Schema.Program} {g frame sender : Func} {b : Raw.Budget} {sp : Span}
    {body : EchoStart.Body} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {code : Raw.Block} {saved : EchoStart.Saved}

private theorem indexed {i j : Nat} {kind : StmtKind}
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (small : i < 9) (hit : (EchoFrameCall.sites sites)[i]? = some (j,kind)) :
    ∃ loc, inner.body[i]? = some ⟨kind,j,loc⟩ := by
  rw [← point.body,List.getElem?_map,List.getElem?_take_of_lt small] at hit
  obtain ⟨⟨op,site,loc⟩,whereAt,equal⟩ := Option.map_eq_some_iff.mp hit
  cases equal
  exact ⟨loc,whereAt⟩

theorem frameControl (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (fn : frame.body = some code) (one : saved.length = 1)
    (steps : 27 ≤ b.steps) (room : 2 < b.depth) :
    EchoStart.run p b plan (EchoStart.cursor saved 22 (body.inside 15)) =
      some (called saved body inner code) := by
  obtain ⟨_,hit⟩ := point.loop
  obtain ⟨_,check⟩ := indexed (j := 24) (kind := EchoFrameCall.checkOp) point (by decide : 0 < 9) rfl
  obtain ⟨_,call⟩ := indexed (j := 25) (kind := EchoFrameCall.frameOp) point (by decide : 1 < 9) rfl
  simp only [EchoStart.run,plan,EchoStart.cursor,EchoStart.Body.inside,EchoStart.Loop.body,Raw.step,
    Raw.dispatch,Raw.phaseStep,Raw.machine,Raw.advance,List.cons_append,List.nil_append,
    List.getElem?_cons_zero,List.getElem?_cons_succ,List.getElem?_nil,Option.map_some,
    Option.map_none,Raw.Config.set,Nat.reduceAdd,Raw.fetch,Bool.and_false,ite_false,Bool.false_eq_true,
    hit,check,call,Raw.plan,Raw.atom,Raw.act,Raw.moving,EchoHandoff.Inner.kind,
    EchoFrameCall.frameOp,EchoFrameCall.checkOp,Raw.invoke,point.call.access.frameFn,fn,one,ite_true,
    show ¬ 23 > b.steps by omega,show ¬ 24 > b.steps by omega,show ¬ 25 > b.steps by omega,
    show ¬ 26 > b.steps by omega,show ¬ 27 > b.steps by omega,show ¬ 2 ≥ b.depth by omega]
  rfl

theorem frameBudget (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (fn : frame.body = some code) (one : saved.length = 1)
    (steps : 22 ≤ b.steps) (depth : 1 < b.depth) :
    EchoStart.run p b plan (EchoStart.cursor saved 22 (body.inside 15)) =
      if 27 ≤ b.steps ∧ 2 < b.depth then some (called saved body inner code) else none := by
  split
  · rename_i enough
    exact frameControl point fn one enough.1 enough.2
  rename_i short
  cases ran : EchoStart.run p b plan (EchoStart.cursor saved 22 (body.inside 15)) with
  | none => rfl
  | some c =>
    have bounded := EchoStart.compareRuns ⟨steps,one.symm ▸ depth⟩ ran (Positive.control point fn one)
    rw [bounded.2] at bounded
    have time : 27 ≤ b.steps := bounded.1.1
    have room : (Positive.pending body inner :: saved).length < b.depth := bounded.1.2
    simp only [List.length_cons,one] at room
    exact (short ⟨time,room⟩).elim

#print axioms frameControl
#print axioms frameBudget
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
