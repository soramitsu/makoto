import HostFlowDynamicPackage
import HostTaskCoverageTable

/-! Instantiate the host rule with the decoded argument requirements
    and postconditions. No auxiliary typing premise remains. Effects may
    change the world. Only the function's own promises constrain returns. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic
open Schema Raw Full Raw.Full.Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {slots : List Nat} {bs : List UInt8}

def promises (args : List Full.Value) : Machine.VC.Contract :=
  fun p f _ m _ v => Promises p f args m.live.store v

def source : Specification :=
  ⟨fun p f args => Static.Admissible p f args ∧ Requires p f args,fun args _ => promises args⟩

theorem typed : Typed slots p source :=
  fun _ _ _ _ _ _ _ legal => legal.1

theorem selected (ok : selection p slots = true) :
    Goals slots p source ↔ Selected slots p source := selectionIff ok typed

theorem sourceIff (read : decodeAll bs = some p) (ok : selection p slots = true)
    (covers : ∀ i f code, p.fns[i]? = some f → f.body = some code → i ∈ slots) :
    (∀ q, Represents bs q ↔ q = p) ∧ (Goals slots p source ↔ whole satisfies p source) :=
  packageIff read ok covers typed

/-- The allocation and task table requires one common threshold across
    all observations and initial worlds for each legal invocation. -/
def Uniform (slots : List Nat) (p : Schema.Program) : Prop :=
  ∀ i ∈ slots, ∀ f code, p.fns[i]? = some f → f.body = some code →
    ∀ args, Static.Admissible p f args → Requires p f args → ∀ input,
      (∀ obs w (b : Raw.Budget), 0 < b.depth →
        Checks slots p i f code args input obs w b true 0 (promises args)) ∧
      (f.mayDiverge = false → ∃ time, ∀ b : Raw.Budget, time < b.depth → time ≤ b.steps →
        ∀ obs w, Checks slots p i f code args input obs w b false time (promises args))

theorem localGoals (ready : Uniform slots p) : Goals slots p source := by
  intro i inside f code idx body args legal input obs w
  obtain ⟨safe,run⟩ := ready i inside f code idx body args legal.1 legal.2 input
  refine ⟨safe obs w,?_⟩
  intro finite
  obtain ⟨time,finish⟩ := run finite
  exact ⟨time,fun b room steps => finish b room steps obs w⟩

#print axioms typed
#print axioms selected
#print axioms sourceIff
#print axioms localGoals
end Makoto.S1.HostLive.StaticFlow.Dynamic
