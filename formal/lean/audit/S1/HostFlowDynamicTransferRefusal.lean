import HostFlowDynamicTransferSource

/-! Counterexamples to any of the three source contracts contradict
    the generated goal table, even when the allocation itself succeeds.
    These results use semantic failures, not failed proof search. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.TransferAudit
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open HostReserve.Shared
open Raw.Full.SharedHeap (Interface Cell)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

open Consume (Caller)
variable [m : Meaning] {bs : List UInt8} {p : Schema.Program} {a : Interface}
    {t : Packet} {depth budget i : Nat} {f g : Func} {args : List Full.Value}
    {code : Block} {o : Heap.Oracle}

omit m in
theorem recover (r : Caller) : Consume.extract r.code = some r := by
  cases r
  simp [Caller.code,Caller.send,Caller.branch,Consume.extract]

/-- One admissible valuation of the actual argument list suffices.
    A producer's precondition cannot be assumed across the call. -/
theorem missingRequirement {r : Caller}
    (ok : check bs a depth budget = some (p,t)) (eqs : Goal.Follows p m)
    (slot : p.fns[i]? = some f) (body : f.body = some r.code) (ret : f.ret = .Unit)
    (callee : p.fns[r.callee]? = some g) (inputs : Static.Admissible p f args)
    (pre : Requires p f args) (missing : ¬ Requires p g args) :
    ¬ Generated.AllGoals p t := by
  intro valid
  have gen := (accepted ok).2.2.1
  have goals := (sufficient gen (valid m eqs)).2
  rcases selected gen slot body with ⟨h,_⟩|⟨j,ds,gs,call,ask,_,row⟩
  · cases ret.symm.trans h.ret
  have same := congrArg Consume.extract (Option.some.inj (body.symm.trans call.code))
  rw [recover,recover] at same
  cases Option.some.inj same
  have index := call.slot
  rw [callee] at index
  cases Option.some.inj index
  exact missing (forwarded call ask (fun x mem => goals _ row x (List.mem_append_left _ mem))
    inputs pre)

theorem badConsumer {q : HostReserve.VC.Input} {out : Consume.Answered}
    (ok : check bs a depth budget = some (p,t)) (eqs : Goal.Follows p m)
    (slot : p.fns[q.fid]? = some f) (body : f.body = some code) (ret : f.ret = .Unit)
    (inputs : Static.Admissible p f q.args) (pre : Requires p f q.args)
    (hit : Consume.entry bs a q o = .success out)
    (failed : ¬ Promises p f q.args out.memory.mem.data.store out.value) :
    ¬ Generated.AllGoals p t := by
  intro valid
  obtain ⟨_,_,run⟩ := atCall ((fromBytes ok).2.2.2.2 valid m eqs) slot body ret inputs pre
  exact failed (((run o).2.2.2 out hit).2.1)

theorem badProducer {q : HostReserve.VC.Input} {out : Export.Result}
    (ok : check bs a depth budget = some (p,t)) (eqs : Goal.Follows p m)
    (slot : p.fns[q.fid]? = some f) (body : f.body = some code)
    (ret : f.ret = .Option (.Shared a.ty)) (inputs : Static.Admissible p f q.args)
    (pre : Requires p f q.args) (hit : Export.entry bs a q o = .success out)
    (failed : ¬ Promises p f q.args out.memory.data.store (SharedAudit.visible out.value)) :
    ¬ Generated.AllGoals p t := by
  intro valid
  have covered := (fromBytes ok).2.2.2.2 valid m eqs
  rcases covered.2 _ _ _ slot body with ⟨_,_,_,_,_,_,_,_,run⟩|⟨_,_,_,call,_⟩
  · exact failed (((run q rfl inputs pre o).2 out hit).2)
  cases call.ret.symm.trans ret

#print axioms recover
#print axioms missingRequirement
#print axioms badConsumer
#print axioms badProducer
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.TransferAudit
