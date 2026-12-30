import HostMixedDeclaration
import HostEchoBoundary

/-! Lift each ordinary function separately. Excluded shared-handle
    entries have no ordinary admissible argument list and cannot be
    counted as executions. They can still run after a handoff. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i next : Nat} {drivers : Drivers} [Meaning]

def Row (p : Schema.Program) (next : Nat) (drivers : Drivers) (i : Nat) :=
  ∀ (f : Func) (code : Raw.Block), p.fns[i]? = some f → f.body = some code →
    ∀ args, Static.Admissible p f args → Requires p f args → ∀ input,
      (∀ (b : Raw.Budget), 0 < b.depth → ∀ obs w fuel,
        let a : HostReserve.VC.Input := ⟨i,args,b,fuel,next,w,input⟩
        Check p a f (drivers obs a) true) ∧
      (f.mayDiverge = false → ∃ depth steps, ∀ b : Raw.Budget,
        0 < b.depth → depth ≤ b.depth → steps ≤ b.steps → ∀ obs w fuel, Bound.threshold b ≤ fuel →
        let a : HostReserve.VC.Input := ⟨i,args,b,fuel,next,w,input⟩
        Check p a f (drivers obs a) false)

theorem rows : Coverage.AllGoals p next drivers ↔ ∀ i, Row p next drivers i := Iff.rfl

theorem ordinary (old : Package.slot Bound.verified p next i) : Row p next drivers i := by
  intro f code hit body args legal pre input
  obtain ⟨safety,total⟩ := old f code hit body args legal pre input
  constructor
  · intro b pos seen w k
    exact Or.inl (inherited hit (HostReserve.VC.functionIff.mpr ((safety b pos seen w).1 k)))
  · intro must
    obtain ⟨d,s,finish⟩ := total must
    refine ⟨d,s,?_⟩
    intro b pos deep long seen w k room
    exact Or.inl (inherited hit
      (HostReserve.VC.functionIff.mpr ((finish b pos deep long seen w).2 rfl k room)))

theorem excluded (none : Package.Echo.NoEntry p i) : Row p next drivers i := by
  obtain ⟨g,_,atFn,_,absent⟩ := none
  intro f code slot _ args legal
  rw [atFn] at slot
  cases slot
  exact False.elim (absent args legal)

theorem outside (boundary : Package.Echo.Boundary p) (rest : i ≠ 10) :
    Row p next drivers i := by
  intro f code hit body
  have present := (Package.Echo.partition (i := i) boundary.table).mp ⟨f,code,hit,body⟩
  rcases present with ordinarySlot | rfl | rfl | rfl
  · exact ordinary (boundary.executed next i ordinarySlot).2 f code hit body
  · exact excluded boundary.worker f code hit body
  · contradiction
  · exact excluded boundary.closure f code hit body

theorem reduce (boundary : Package.Echo.Boundary p) :
    Coverage.AllGoals p next drivers ↔ Row p next drivers 10 := by
  rw [rows]
  constructor
  · exact fun all => all 10
  · intro main i
    by_cases same : i = 10
    · exact same.symm ▸ main
    · exact outside boundary same

#print axioms rows
#print axioms ordinary
#print axioms excluded
#print axioms outside
#print axioms reduce
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
