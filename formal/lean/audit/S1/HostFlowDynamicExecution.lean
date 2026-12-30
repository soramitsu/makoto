import HostFlowDynamicExtended
import HostHeapStepBudget

/-! The selected contract can use one common threshold for every
    initial world and observation. Recover the exact local obligations
    with that quantifier order, including for non-host package proofs. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic
open Schema Raw Full Raw.Full.Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable [Meaning] {p : Schema.Program} {slots : List Nat}

def Execution (slots : List Nat) (p : Schema.Program) : Prop :=
  ∀ i ∈ slots, ∀ f code, p.fns[i]? = some f → f.body = some code →
    ∀ args, Static.Admissible p f args → Requires p f args → ∀ input,
      (∀ obs w (b : Raw.Budget), 0 < b.depth → ∀ n,
        satisfies p i args input obs w b n true (promises args)) ∧
      (f.mayDiverge = false → ∃ time, ∀ b : Raw.Budget, time < b.depth → time ≤ b.steps →
        ∀ obs w n, time ≤ n → satisfies p i args input obs w b n false (promises args))

theorem executes (ok : selection p slots = true) (ready : Uniform slots p) :
    Execution slots p := by
  intro i inside f code idx body args good pre input
  obtain ⟨safe,run⟩ := ready i inside f code idx body args good pre input
  refine ⟨fun obs w b depth _ => functionIff.mp (StaticFlow.condition ok inside idx body good
    depth (safe obs w b depth) (by simp)),?_⟩
  intro must
  obtain ⟨time,finish⟩ := run must
  refine ⟨10*time+4,?_⟩
  intro b depth steps obs w n fuel
  exact functionIff.mp (condition ok inside idx body good
    (finish b (by omega) (by omega) obs w) (by omega) (by omega) fuel)

theorem selectExecution (run : Execution slots p) : Selected slots p source := by
  intro i inside f code idx body args legal input obs w
  obtain ⟨safe,finish⟩ := run i inside f code idx body args legal.1 legal.2 input
  refine ⟨safe obs w,?_⟩
  intro must
  obtain ⟨time,done⟩ := finish must
  exact ⟨time+1,time,time,by omega,fun b depth steps => done b depth steps obs w⟩

theorem extract (run : Execution slots p) : Uniform slots p := by
  intro i inside f code idx body args good pre input
  obtain ⟨_,finish⟩ := run i inside f code idx body args good pre input
  refine ⟨fun obs w => (complete (selectExecution run)
    i inside f code idx body args ⟨good,pre⟩ input obs w).1,?_⟩
  intro must
  obtain ⟨time,done⟩ := finish must
  refine ⟨time,?_⟩
  intro b depth steps obs w
  have generated := (functionIff.mpr (done b depth steps obs w time (Nat.le_refl _))).2
  have entry : Raw.beginAt machine p i = some ⟨Raw.start machine i code,[],0⟩ := by
    simp [Raw.beginAt,idx,body]
  refine ⟨clock p f obs b (promises args p f) time,?_,totalDuties⟩
  intro r ok
  simp only [Machine.VC.initial,idx,entry,ok,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def] at generated
  exact ⟨time,by simp,generated⟩

theorem executionIff (ok : selection p slots = true) :
    Uniform slots p ↔ Execution slots p := ⟨executes ok,extract⟩

#print axioms executes
#print axioms selectExecution
#print axioms extract
#print axioms executionIff
end Makoto.S1.HostLive.StaticFlow.Dynamic
