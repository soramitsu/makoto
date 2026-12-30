import HostTypedQuotaChecked
import HostMixedDeclaration

/-! Strengthen the original function table at its own resource
    thresholds. Keep its quantifiers over admissible arguments,
    read streams, observations, stack budgets and allocation choices.
    The total case uses the same thresholds for every environment. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Deadline
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs}
    {input : HostReserve.VC.Input} {a : HostBox.Request obs} {limit : Bool}
    {rest : Driver obs} {x : Node obs} {bs : List UInt8} {n i : Nat}
    {rates : Nat → Nat} {o : Heap.Oracle} {tape : Machine.Tape obs}
    {answers : Bounded.Responses obs} {accept : Raw.Full.Value → Bool} {cut : Pool obs → Bool}

variable {cursor : Nat} {drivers : Drivers}

def Valid [Meaning] (bs : List UInt8) (p : Schema.Program) (input : HostReserve.VC.Input)
    (f : Func) (rest : Driver obs) (limit : Bool) :=
  Coverage.Valid bs p input f rest limit ∧
    ∀ o (rs : Machine.Tape obs) x, Dispatch.read bs (actual input o rs) = .handoff x →
      Outcome p (actual input o rs) f rest limit x

theorem valid [Meaning] (dec : Raw.decodeAll bs = some p)
    (proof : Check p input f rest limit) : Valid bs p input f rest limit :=
  ⟨sound dec proof,fun _ _ _ hit => checked dec proof hit⟩

def Table [Meaning] (bs : List UInt8) (p : Schema.Program) (cursor : Nat) (drivers : Drivers) :=
  across (fun prog a fn {_} d allow => Valid bs prog a fn d allow) p cursor drivers

theorem table [Meaning] (dec : Raw.decodeAll bs = some p)
    (goals : AllGoals p cursor drivers) : Table bs p cursor drivers := by
  intro i f code slot body args legal pre input
  obtain ⟨safety,total⟩ := goals i f code slot body args legal pre input
  refine ⟨fun b pos seen w k => valid dec (safety b pos seen w k),?_⟩
  intro must
  obtain ⟨d,s,finish⟩ := total must
  exact ⟨d,s,fun b pos deep long seen w k room =>
    valid dec (finish b pos deep long seen w k room)⟩

def Correct (bs : List UInt8) (p : Schema.Program) (drivers : Drivers) :=
  Transcript.Certified bs p drivers ∧
    ∀ m, Raw.Full.Goal.Follows p m → ∀ cursor, @Table m bs p cursor drivers

theorem correct (dec : Raw.decodeAll bs = some p)
    (goals : Transcript.Obligations p drivers) : Correct bs p drivers :=
  ⟨Transcript.correct dec goals,fun m eqs k =>
    @table _ _ k drivers m dec ((goals.2 m eqs).2 k)⟩

#print axioms valid
#print axioms table
#print axioms correct
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Deadline
