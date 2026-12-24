import DispatchRelation
import TopVariant

/-! Close the repaired wrapper and decoder link. The abstract step
takes a wrapper fuel bound. The observation bound is separate. Only
successful steps are resumed. A boundary is reported, never counted
as a successful stop. -/
namespace NiuePay.TopControl.Relation
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
variable {α β : Type} {R : α → β → Prop}

/-- Both the real dispatch table and the compiler-generated wrappers
are fixed here. A common callback implementation may still be stateful. -/
theorem common (execute : Execute α) (external : Handler α) (depth : Nat) :
    run patched (connected execute external true) depth =
      run sail (connected execute external false) depth :=
  patched_dispatch Dispatch.decode Dispatch.decode_eq (invoke execute) external depth

theorem common_prefix (execute : Execute α) (external : Handler α) (depth count : Nat) :
    record (run patched (connected execute external true) depth .step []) count =
    record (run sail (connected execute external false) depth .step []) count := by
  rw [common]

variable {left : Execute α} {right : Execute β} {externalC : Handler α} {externalS : Handler β}

theorem simulation (h : Duties R left right externalC externalS) (depth : Nat)
    (proc : Proc) (args : List Nat) {c s} (start : State R c s) :
    Result R (run patched (connected left externalC true) depth proc args c)
      (run sail (connected right externalS false) depth proc args s) := by
  rw [patched_unrestricted]
  exact dispatch h sail depth proc args start

theorem prefixes (h : Duties R left right externalC externalS) (depth count : Nat)
    {c s} (start : State R c s) :
    Trace R (record (run patched (connected left externalC true) depth .step []) count c)
      (record (run sail (connected right externalS false) depth .step []) count s) :=
  history (fun _ _ state => simulation h depth .step [] state) count start

structure Snapshot (γ : Type) where
  regs : Reg → Nat
  see : Int
  other : γ

inductive Observation (γ : Type)
  | normal (w : Snapshot γ) (first second : Nat)
  | fault (w : Snapshot γ) (error : Fault)
  | stopped (w : Snapshot γ)
  | boundary (why : Boundary)

variable {γ : Type}

def sample (obs : α → γ) (w : World α) : Snapshot γ := ⟨w.reg,w.see,obs w.aux⟩
def observe (obs : α → γ) : Outcome α → Observation γ
  | .ok w a b => .normal (sample obs w) a b
  | .thrown w e => .fault (sample obs w) e
  | .stop w => .stopped (sample obs w)
  | .outside why => .boundary why

theorem observations (h : Duties R left right externalC externalS)
    (readC : α → γ) (readS : β → γ) (same : ∀ a b, R a b → readC a = readS b)
    (depth count : Nat) {c s} (start : State R c s) :
    (record (run patched (connected left externalC true) depth .step []) count c).map (observe readC) =
    (record (run sail (connected right externalS false) depth .step []) count s).map (observe readS) := by
  apply (prefixes h depth count start).project
  intro x y related
  cases related with
  | ok rel _ _ | thrown rel _ | stop rel =>
    simp only [observe,sample,rel.regs,rel.see,same _ _ rel.aux]
  | outside => rfl

theorem wrong_see {c s} (ne : c.see ≠ s.see) : ¬ State R c s :=
  fun state => ne state.see

theorem wrong_pc {c s} (ne : c.reg .pc ≠ s.reg .pc) : ¬ State R c s :=
  fun state => ne (congrFun state.regs .pc)

theorem wrong_error {c s} {a b : Fault} (ne : a ≠ b) :
    ¬ Result R (.thrown c a) (.thrown s b) := by
  intro related
  cases related
  exact ne rfl

theorem lost_throw {c s} {a b e} :
    ¬ Result R (.ok c a b) (.thrown s e) := by
  intro related
  cases related

theorem false_stop {c why} :
    ¬ Result R (.stop c) (.outside why) := by
  intro related
  cases related

#print axioms common
#print axioms common_prefix
#print axioms simulation
#print axioms prefixes
#print axioms observations
#print axioms wrong_see
#print axioms wrong_pc
#print axioms wrong_error
#print axioms lost_throw
#print axioms false_stop
end NiuePay.TopControl.Relation
