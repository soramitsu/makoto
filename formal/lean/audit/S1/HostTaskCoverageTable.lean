import HostTaskCoverageChecks

/-! Match the resource quantifiers of the allocating function table.
    Safety includes every allowance. For total functions a single depth
    and step threshold works for all environments and all larger budgets. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Bound (threshold)
abbrev Drivers := (obs : Machine.Obs) → HostReserve.VC.Input → Driver obs
abbrev Judgment := Schema.Program → HostReserve.VC.Input → Func →
  {obs : Machine.Obs} → Driver obs → Bool → Prop

def across [Meaning] (judge : Judgment) (p : Schema.Program) (next : Nat)
    (drivers : Drivers) : Prop :=
  ∀ (i : Nat) (f : Func) (code : Raw.Block), p.fns[i]? = some f → f.body = some code →
    ∀ args, Static.Admissible p f args → Requires p f args → ∀ input,
      (∀ (b : Raw.Budget), 0 < b.depth → ∀ obs w fuel,
        let a : HostReserve.VC.Input := ⟨i,args,b,fuel,next,w,input⟩
        judge p a f (drivers obs a) true) ∧
      (f.mayDiverge = false → ∃ depth steps, ∀ b : Raw.Budget,
        0 < b.depth → depth ≤ b.depth → steps ≤ b.steps → ∀ obs w fuel, threshold b ≤ fuel →
        let a : HostReserve.VC.Input := ⟨i,args,b,fuel,next,w,input⟩
        judge p a f (drivers obs a) false)

variable [Meaning] {next : Nat} {drivers : Drivers}

def AllGoals (p : Schema.Program) (next : Nat) (drivers : Drivers) :=
  across (fun prog a fn {_} d allow => Check prog a fn d allow) p next drivers

def Correct (bs : List UInt8) (p : Schema.Program) (next : Nat) (drivers : Drivers) :=
  across (fun prog a fn {_} d allow => Valid bs prog a fn d allow) p next drivers

theorem table (dec : Raw.decodeAll bs = some p)
    (goals : AllGoals p next drivers) : Correct bs p next drivers := by
  intro i f code slot body args legal pre input
  obtain ⟨safety,total⟩ := goals i f code slot body args legal pre input
  refine ⟨fun b pos seen w k => sound dec (safety b pos seen w k),?_⟩
  intro must
  obtain ⟨d,s,finish⟩ := total must
  exact ⟨d,s,fun b pos deep long seen w k room =>
    sound dec (finish b pos deep long seen w k room)⟩

theorem liftTable (orig : HostReserve.VC.Package.AllGoals p next) :
    AllGoals p next drivers := by
  intro i f code slot body args legal pre input
  obtain ⟨safety,total⟩ :=
    HostReserve.VC.Package.equivalent.mp orig i f code slot body args legal pre input
  constructor
  · intro b pos seen w k
    exact Or.inl (inherited slot (HostReserve.VC.functionIff.mpr ((safety b pos seen w).1 k)))
  · intro must
    obtain ⟨d,s,finish⟩ := total must
    refine ⟨d,s,?_⟩
    intro b pos deep long seen w k room
    exact Or.inl (inherited slot
      (HostReserve.VC.functionIff.mpr ((finish b pos deep long seen w).2 rfl k room)))

theorem fromBytes (dec : Raw.decodeAll bs = some p) (goals : ∀ next, AllGoals p next drivers) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧ ∀ next, Correct bs p next drivers :=
  ⟨Raw.uniqueAt dec,fun n => table dec (goals n)⟩

#print axioms table
#print axioms liftTable
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage
