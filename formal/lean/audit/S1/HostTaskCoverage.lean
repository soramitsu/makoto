import HostTaskProgram
import HostHeapContracts

/-! Keep safety at every depth, clock and fuel separate from the
    requirement to return with sufficient resources. Limits are allowed
    only in the former judgment and only on the ordinary interpreter. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC (actual boot)
open Tasks.Selection.Terminal.Search
variable [Meaning] {input : HostReserve.VC.Input} {a : HostBox.Request obs} {limit : Bool}
    {rest : Driver obs} {out : Dispatch.Result obs} {c : Raw.Config Raw.Window} {t : Store}

def Result (p : Schema.Program) (a : HostBox.Request obs) (f : Func)
    (rest : Driver obs) (limit : Bool) (out : Dispatch.Result obs) : Prop :=
  match out with
  | .ordinary (.rejected why ..) => why = .limit ∧ limit = true
  | _ => Service.Correct p a f rest out ∧
      (limit = false → ∃ rates, Complete p a f rest rates out)

def Valid (bs : List UInt8) (p : Schema.Program) (input : HostReserve.VC.Input)
    (f : Func) (rest : Driver obs) (limit : Bool) : Prop :=
  ∃ c t, Initial p input f c t ∧ ∀ o, ∀ rs : Machine.Tape obs,
    let a := actual input o rs
    Result p a f rest limit (Dispatch.read bs a)

def Ordinary (p : Schema.Program) (input : HostReserve.VC.Input)
    (f : Func) (obs : Machine.Obs) (limit : Bool) : Prop :=
  ∃ c t, Initial p input f c t ∧
    generate p f obs input.budget limit (post p input f) never input.fuel c (boot input f t)

theorem ordinary (dec : Raw.decodeAll bs = some p) (proof : Ordinary p input f obs limit) :
    Valid bs p input f rest limit := by
  obtain ⟨c,t,init,gen⟩ := proof
  refine ⟨c,t,init,?_⟩
  intro o rs
  have good := (entry init dec).mp gen o rs
  dsimp only
  cases eq : Dispatch.read bs (actual input o rs) with
  | handoff =>
    rw [eq] at good
    exact False.elim good
  | ordinary answer =>
    rw [eq] at good
    cases answer with
    | rejected => exact good
    | success =>
      have done := restored init dec eq
      exact ⟨⟨done,good⟩,fun _ => ⟨fun _ => 0,done,good⟩⟩

theorem inherited (slot : p.fns[input.fid]? = some f)
    (checked : HostReserve.VC.conditions p input obs limit
      (HostReserve.VC.Bound.visiblePost (HostReserve.VC.Package.promises input.args))) :
    Ordinary p input f obs limit := by
  obtain ⟨depth,g,c,t,found,start,prep,gen⟩ := checked
  cases Option.some.inj (slot.symm.trans found)
  exact ⟨c,t,⟨depth,slot,start,prep⟩,compatible.mpr gen⟩

#print axioms ordinary
#print axioms inherited
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage
