import LoanNestedContracts
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Contracts
open Makoto.S1.Bridge.LoanGoals.LoanWeights.Sparse
open Sequence.Certificates.Link.Combined.Second
open Makoto.S1.CoreVC.Native NativeProof
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 30000000

/-- Evaluate every stated postcondition on the entry scalar arguments
and the actual return. The stronger operational contract also preserves
the entry byte in slot zero of the final frame. -/
def Ensured (p : Schema.Program) (id : Nat) (before : Frame)
    (extra : Option Value → Frame → Prop) (v : Option Value) (s : Frame) :=
  extra v s ∧ ∃ spec, specification p id = some spec ∧
    Satisfied before none spec.pre ∧ Satisfied before v spec.post

theorem count_ensured {p : Schema.Program} {id limit : Nat} {o : Nat → Choice}
    {n : Nat} {array final : Value} {loops : List LoopSpec}
    (claim : specification p id = some (mainSpec loops))
    (ok : Good p id limit (argument n array) (contract n final) o) :
    Good p id limit (argument n array)
      (Ensured p id (argument n array) (contract n final)) o := by
  obtain ⟨code,v,t,i,body,h,result⟩ := ok
  refine ⟨code,v,t,i,body,⟨h,mainSpec loops,claim,?_,?_⟩,result⟩
  · simp [Satisfied,mainSpec]
  · simp [Satisfied,mainSpec,countClaim,CoreVC.eval,Bridge.compute,scalarState,number,h.1,
      Value.num,argument,bindArray,setSlot]

theorem nested_post {p : Schema.Program}
    (read : Windows.CoreBytes.Projected (Sequence.Certificates.Identity.pack dataCore) Schema.decode p)
    {n : Nat} (fit : n ≤ 255) (r : Steps.Input) (o : Nat → Choice) :
    Good p 9 13 (argument n r.value)
      (Ensured p 9 (argument n r.value) (contract n r.write.value)) o := by
  cases same_core.unique read
  exact count_ensured count_spec (checked_execution same_core fit r o).2

theorem plain_post {n : Nat} (fit : n ≤ 255) (r : Steps.Input) (o : Nat → Choice) :
    Good merged 9 7 (argument n r.value)
      (Ensured merged 9 (argument n r.value) (contract n r.write.value)) o :=
  count_ensured plain_spec
    (arbitrary_body Structured.original (Structured.derive fit r.a r.b r.c r.d) rfl o)

theorem step_post {p : Schema.Program} (links : Interface p)
    (source : specification p 10 = some helper) (s : Frame) (r : Steps.Input)
    (o : Choice) {k : Int} (byte : 0 ≤ k ∧ k ≤ 255)
    (pre : Satisfied (argument k r.value) none helper.pre) :
    let saved := retained s k r.value
    ∃ t, invoke p o.val saved .step = some t ∧
      Ensured p 10 (argument k r.value)
        (fun v u => v = some (.num .u8 (k-1)) ∧ u 1 = some r.write.value) (t 5) t := by
  have test := pre (.bin .gt (.localVar 0) (.lit 0)) (by simp [helper])
  have pos : k > 0 := by
    simpa [CoreVC.eval,Bridge.compute,scalarState,number,Value.num,argument,bindArray,setSlot] using test
  have run := physical linked s r.a r.b r.c r.d ⟨pos,byte.2⟩ o.property
  have eq : invoke p o.val = Loop.applyOp merged o.val := by
    funext f op
    cases op <;> try rfl
    · simp only [invoke,Loop.applyOp,suspendedStep,links.1,links.2,linked.loans,linked.calls]
    · simp only [invoke,Loop.applyOp,suspendedExit,links.1,links.2,linked.loans,linked.calls]
  rw [eq]
  refine ⟨_,run,⟨rfl,rfl⟩,helper,source,pre,?_⟩
  simp [Satisfied,helper,CoreVC.eval,Bridge.compute,scalarState,number,Value.num,argument,bindArray,setSlot]

theorem back_edge {n k i : Int} {s t : Frame} {r u : Steps.Input}
    (old : Steps.Header n k i) (start : Steps.Ready n k i r s)
    (next : Steps.Advance n k i) (finish : Steps.Ready n (k-1) (i+1) u t) :
    At outer s k ∧ At outer t (k-1) ∧ k-1 < k :=
  ⟨(invariants old start).1,(invariants next.1 finish).1,next.2.2⟩

#print axioms count_ensured
#print axioms nested_post
#print axioms plain_post
#print axioms step_post
#print axioms back_edge
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Contracts
