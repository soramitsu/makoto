import HostCellOptionCheck
import HostCellConstructorWrap

/-! The optional operation is independent of the budget once both
    branches fit. A switch cannot be intercepted as an allocation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.OptionStep
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {obs : Machine.Obs} {p : Schema.Program} {b : Raw.Budget}
    {u : Node obs} {k : Tasks.Kind} {code : Raw.Block} {pc n : Nat}
    {a d r loc last : Span}


theorem equalPath {other : Raw.Budget} (ok : Loaded p u) (ctrl : u.ctrl = frame code pc n)
    (check : scan k code pc = true) (paid : n+3 ≤ b.steps) (funded : n+3 ≤ other.steps) :
    unwrap p b u k = unwrap p other u k := by
  obtain ⟨_,_,_,_,_,sites⟩ := scanned check
  have cost : denialCost k ≤ 3 := by cases k <;> decide
  have yes := (grant ok ctrl sites paid).trans (grant ok ctrl sites funded).symm
  have no := (refuse (b := b) ok ctrl sites (by omega)).trans
    (refuse (b := other) ok ctrl sites (by omega)).symm
  simp only [unwrap,yes,no]

theorem selected (ctrl : u.ctrl = frame code pc n) (check : scan k code pc = true) :
    Constructor.current u = none := by
  obtain ⟨_,_,_,_,_,sites⟩ := scanned check
  simp only [Constructor.current,ctrl,frame,Raw.machine,Raw.advance,sites.test,Option.map_some,
    Option.bind_eq_bind,Option.bind_some]
  cases k <;> rfl

theorem unspent (ctrl : u.ctrl = frame code pc n) (check : scan k code pc = true)
    (room : n < b.steps) : spent Raw.machine b u.ctrl = false := by
  obtain ⟨_,_,_,_,_,sites⟩ := scanned check
  simp [spent,ctrl,frame,Raw.machine,Raw.advance,sites.test,Nat.not_le.mpr room]

#print axioms equalPath
#print axioms selected
#print axioms unspent
end Makoto.S1.HostLive.StaticFlow.CellStep.OptionStep
