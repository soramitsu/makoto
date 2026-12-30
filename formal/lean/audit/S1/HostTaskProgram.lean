import HostTaskContract
import HostTaskEchoWitness

/-! A driver and observation type are fixed for the whole judgment.
    For every declared body and admitted call, choose the budget before
    seeing an allocation stream or reply tape. The code itself chooses
    the termination rule. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.TaskPackage
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC (actual)

variable [Meaning] {rest : HostReserve.VC.Input → Driver obs}

def configure (a : HostReserve.VC.Input) (b : Raw.Budget) (fuel : Nat) := {a with budget := b, fuel}

def Admitted (p : Schema.Program) (a : HostReserve.VC.Input) (f : Func) :=
  p.fns[a.fid]? = some f ∧ f.body.isSome = true ∧
    Static.Admissible p f a.args ∧ Requires p f a.args

def AllGoals (p : Schema.Program) (rest : HostReserve.VC.Input → Driver obs) :=
  declarations p = true ∧ Callback.inspect p = true ∧
  ∀ a f, Admitted p a f → ∃ b fuel, let input := configure a b fuel
    ContractMode.AllGoals p input f (rest input)

def Correct (p : Schema.Program) (rest : HostReserve.VC.Input → Driver obs) (bs : List UInt8) :=
  (∀ u, Raw.Represents bs u ↔ u = p) ∧ declarations p = true ∧ permissions p = true ∧
  (∀ (i : Nat) (f : Func) (d : Link), p.fns[i]? = some f → d ∈ edges f → d.kind ≠ .spawn → f.mayDiverge = false →
    ∃ g, p.fns[d.target]? = some g ∧ g.mayDiverge = false) ∧
  ∀ a f, Admitted p a f → ∃ b fuel, let input := configure a b fuel
    ContractMode.Correct p input f (rest input) bs

omit [Meaning] in
theorem synchronous (ok : Callback.inspect p = true)
    (slot : p.fns[i]? = some f) (hit : edge ∈ edges f)
    (same : edge.kind ≠ .spawn) (total : f.mayDiverge = false) :
    ∃ g, p.fns[edge.target]? = some g ∧ g.mayDiverge = false := by
  obtain ⟨g,found,mode,_⟩ := Callback.link ok slot hit
  refine ⟨g,found,?_⟩
  cases kind : edge.kind with
  | call => simpa [Callback.accepts,kind,total] using mode
  | spawn => contradiction
  | lock =>
    simp [Callback.accepts,kind] at mode
    exact mode.1.2

theorem correct (dec : Raw.decodeAll bs = some p) (ok : AllGoals p rest) :
    Correct p rest bs := by
  refine ⟨Raw.uniqueAt dec,ok.1,(Bool.and_eq_true_iff.mp ok.2.1).1,fun _ _ _ => synchronous ok.2.1,?_⟩
  intro a f valid
  obtain ⟨b,n,goals⟩ := ok.2.2 a f valid
  exact ⟨b,n,ContractMode.entry dec goals⟩

#print axioms synchronous
#print axioms correct
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.TaskPackage
