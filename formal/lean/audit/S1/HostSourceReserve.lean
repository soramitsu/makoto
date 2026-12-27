import HostBorrowFlow
import HostHeapContracts

/-! Transfer uniform host execution bounds to the allocating machine.
    The caller supplies results for every decoded body. The bounds are
    chosen before the host input, observation and initial world. -/
namespace Makoto.S1.HostLive.StaticFlow.SourceReserve
open Schema Raw Full Goal HostReserve
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {p : Schema.Program}

/-- A package with ordinary bodies has no body attached to an allocator. -/
theorem declarations
    (ordinary : ∀ (i : Nat) (f : Func) code, p.fns[i]? = some f → f.body = some code → f.intrinsic = none) :
    Bridge.declarations p = true := by
  unfold Bridge.declarations
  apply List.all_eq_true.mpr
  intro f mem
  cases body : f.body with
  | none => split <;> rfl
  | some code =>
    obtain ⟨i,idx⟩ := List.mem_iff_getElem?.mp mem
    rw [ordinary i f code idx body]

variable [Meaning]

def Uniform (p : Schema.Program) : Prop :=
  ∀ (i : Nat) (f : Func) code, p.fns[i]? = some f → f.body = some code → ∀ args,
    Static.Admissible p f args → Goal.Requires p f args →
    ∃ depth steps fuel : Nat, 0 < depth ∧ ∀ input obs w (b : Raw.Budget), 0 < b.depth →
      ∀ (limit : Bool) (n : Nat), (limit = false → depth ≤ b.depth ∧ steps ≤ b.steps ∧ fuel ≤ n) →
        Machine.VC.satisfies p i args input obs w b n limit (Sequence.promises args)

theorem transfer {a : VC.Input} {obs : Machine.Obs} {limit : Bool}
    (decl : Bridge.declarations p = true)
    (proof : Machine.VC.satisfies p a.fid a.args a.input obs a.world a.budget
      (VC.Bound.threshold a.budget) limit (Sequence.promises a.args)) :
    VC.Package.goals p a obs limit (VC.Package.promises a.args) := by
  apply VC.functionIff.mpr
  have kept := Bridge.extendEntry (a := VC.Bound.atFuel a (VC.Bound.threshold a.budget))
    (obs := obs) (post := Sequence.promises a.args) decl (Machine.VC.functionIff.mpr proof)
  apply VC.Package.weaken _ (VC.functionIff.mp kept)
  rintro g c z v ⟨_,_,post,_,_⟩
  exact post

/-- The fresh-name stock is sized by the driver's cutoff. In the total
    case, raise the step threshold enough to cover the required fuel. -/
theorem allGoals (decl : Bridge.declarations p = true) (runs : Uniform p) (next : Nat) :
    VC.Package.AllGoals p next := by
  intro i f code fn body args legal pre input
  obtain ⟨d,s,n,_,run⟩ := runs i f code fn body args legal pre
  constructor
  · intro b depth obs w
    apply transfer decl
    exact run input obs w b depth true _ (by simp)
  · intro _
    refine ⟨d,max s ((n + 5) / 10),?_⟩
    intro b depth room steps obs w
    apply transfer decl
    apply run input obs w b depth false
    intro _
    change d ≤ b.depth ∧ s ≤ b.steps ∧ n ≤ 10*b.steps+4
    omega

theorem reserve (decl : Bridge.declarations p = true) (runs : Uniform p) (next : Nat) :
    VC.Package.AllGoals p next ∧ VC.Package.Correct p next := by
  have goals := allGoals decl runs next
  exact ⟨goals,VC.Package.equivalent.mp goals⟩

#print axioms declarations
#print axioms allGoals
#print axioms reserve
end Makoto.S1.HostLive.StaticFlow.SourceReserve
