import HostConditionFunction
import HostInvariant

/-! Check every function with a body at the index given by the program.
    The specification supplies the meaning of the decoded contracts and
    the legal external arguments, not an inventory of functions. -/
namespace Makoto.S1.HostLive.Machine.VC
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {C : Type} {obs : Obs} {p : Schema.Program} {f g : Func} {k : StmtKind}
  {m : Calls.State} {a : Site} {w u : Effects.World} {b : Raw.Budget} {n : Nat}
  {cur : Raw.Cursor C} {c : Raw.Config C} {Q : Machine.Goal C} {limit : Bool}

structure Specification where
  legal : Schema.Program → Func → List Raw.Full.Value → Prop
  ensures : List Raw.Full.Value → Effects.World → Contract

abbrev Judgment := Schema.Program → Nat → List Raw.Full.Value → Calls.Oracle →
  Obs → Effects.World → Raw.Budget → Nat → Bool → Contract → Prop

def whole (check : Judgment) (p : Schema.Program) (spec : Specification) : Prop :=
  ∀ i f code, p.fns[i]? = some f → f.body = some code →
    ∀ args, spec.legal p f args → ∀ input obs w,
      (∀ b : Raw.Budget, 0 < b.depth → ∀ n,
        check p i args input obs w b n true (spec.ensures args w)) ∧
      (f.mayDiverge = false → ∃ depth steps fuel, 0 < depth ∧
        ∀ b : Raw.Budget, depth ≤ b.depth → steps ≤ b.steps → ∀ n, fuel ≤ n →
          check p i args input obs w b n false (spec.ensures args w))

theorem packageIff (p : Schema.Program) (spec : Specification) :
    whole conditions p spec ↔ whole satisfies p spec := by
  have eq : conditions = satisfies := by
    funext p i args input obs w b n limit post
    exact propext functionIff
  rw [eq]

theorem packageFromBytes {bs : List UInt8} {spec : Specification}
    (read : Raw.decodeAll bs = some p) (goals : whole conditions p spec) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ whole satisfies p spec :=
  ⟨Raw.uniqueAt read,(packageIff p spec).mp goals⟩

/-- A uniform safety argument requires one invariant for the fixed
    control budget. Its one-step condition makes no reference to fuel. -/
theorem allFuel {i : Nat} {args : List Raw.Full.Value} {input : Calls.Oracle}
    {post : Contract} {z : Raw.Config Raw.Window} {s : Store}
    (idx : p.fns[i]? = some f) (start : Raw.beginAt Raw.machine p i = some z)
    (prepared : Calls.prepare p f args = some s) (depth : 0 < b.depth) :
    (∀ fuel, conditions p i args input obs w b fuel true post) ↔
    ∃ I : Continue Raw.Window, I z (Calls.boot f i s b input) w ∧
      invariant Raw.machine p f obs b (post p f) I := by
  have init : initial p i args = some (f,z,s) := by simp [initial,idx,start,prepared]
  rw [invariantIff]
  simp only [conditions,depth,true_and,init]
  exact forall_congr' fun _ => equivalent

/-- A reached malformed host operation has no proof in either policy.
    Occupying a shared view or lacking the relevant effect is fatal. -/
theorem refused (room : spent cur b c = false) (site : markedAt cur p c.live.stack = some k)
    (bad : check p m k = none) :
    ¬ generate cur p f obs b limit Q (n+1) c m w :=
  fun ok => invalid room site bad (equivalent.mp ok)

theorem zeroDepth {i : Nat} {args : List Raw.Full.Value} {input : Calls.Oracle}
    {post : Contract} {steps : Nat} :
    ¬ conditions p i args input obs w ⟨steps,0⟩ n limit post :=
  fun ok => Nat.lt_irrefl _ ok.1

theorem zeroFuel : ¬ generate cur p f obs b false Q 0 c m w := by
  simp [generate]

#print axioms packageFromBytes
#print axioms allFuel
end Makoto.S1.HostLive.Machine.VC
