import HostTaskDescent

/-! One tick of a caller pays for a full new worker of any lower
    level and still leaves a strict decrease. The worker can start
    at zero ticks. Ordinary actions need only advance their clock
    and keep the same declaration or follow a checked call chain. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {xs : List Stmt} {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}
variable {u v w : Node obs}

def credit (b : Raw.Budget) : Nat → Nat
  | 0 => 0
  | n+1 => b.steps * (credit b n + 1) + 1

def rates (p : Schema.Program) (b : Raw.Budget) (i : Nat) := credit b (level p i)

theorem mono (b : Raw.Budget) (le : i ≤ j) : credit b i ≤ credit b j := by
  induction j generalizing i with
  | zero =>
    have : i = 0 := by omega
    rw [this]; exact Nat.le_refl _
  | succ j ih =>
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      simp only [credit]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right (ih (by omega)) _)) _

abbrev procedure (q : Node obs) := q.data.host.calls.live.fid

def Advance (p : Schema.Program) (b : Raw.Budget) (u v : Node obs) :=
  u.ctrl.ticks < b.steps ∧ u.ctrl.ticks < v.ctrl.ticks ∧
    (procedure u = procedure v ∨ Chain p (procedure u) (procedure v))

def Launch (p : Schema.Program) (u w : Node obs) :=
  ∃ f site, p.fns[procedure u]? = some f ∧
    Link.mk .spawn site (procedure w) ∈ edges f

theorem funded (ok : review p = .accepted) (made : Launch p u w) (b : Raw.Budget) :
    price b (rates p b) w ≤ rates p b (procedure u) := by
  obtain ⟨f,site,atF,edge⟩ := made
  have less : level p (procedure w) < level p (procedure u) := lower ok atF edge
  have reserve := mono b (Nat.succ_le_of_lt less)
  rw [credit] at reserve
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _) reserve

theorem paid (ok : review p = .accepted) (go : Advance p b u v) :
    price b (rates p b) v + rates p b (procedure u) < price b (rates p b) u := by
  obtain ⟨room,tick,linked⟩ := go
  have cost : rates p b (procedure v) ≤ rates p b (procedure u) := by
    rcases linked with same|path
    · rw [same]; exact Nat.le_refl _
    exact mono b (Nat.le_of_lt (path.checked ok).1)
  have saved : (b.steps - v.ctrl.ticks) * (rates p b (procedure v) + 1) +
      (rates p b (procedure u) + 1) ≤ (b.steps - u.ctrl.ticks) * (rates p b (procedure u) + 1) := by
    have drop := Nat.mul_le_mul_left (b.steps - v.ctrl.ticks) (Nat.add_le_add_right cost 1)
    have cap := Nat.mul_le_mul_right (rates p b (procedure u) + 1)
      (show b.steps - v.ctrl.ticks + 1 ≤ b.steps - u.ctrl.ticks by omega)
    rw [Nat.add_mul,Nat.one_mul] at cap
    exact Nat.le_trans (Nat.add_le_add_right drop _) cap
  unfold price
  unfold procedure at *
  omega

theorem spawnCost (ok : review p = .accepted) (go : Advance p b u v) (made : Launch p u w) :
    price b (rates p b) v + price b (rates p b) w < price b (rates p b) u :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (funded ok made b) _) (paid ok go)

#print axioms mono
#print axioms funded
#print axioms paid
#print axioms spawnCost
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
