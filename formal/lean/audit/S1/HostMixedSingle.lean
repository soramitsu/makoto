import HostMixedWorkers

/-! No successful setup is assumed here. A renewable dispatcher
    gives one reference table for every allowed caller clock, even
    if setup failed. Inspect the original entry at 38 just once. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


variable {k : Nat} {o : Heap.Oracle} {s : HostBox.Memory obs}
  {stmt : StmtKind} {c : Raw.Config Raw.Window}

open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Entry.Transcript (Report listen agrees turns trial)
variable {worker : Raw.Budget} {minimum extra steps : Nat} {pick : Profiles.Policy}
    {r : Report emptyObs} {rs : Machine.Tape emptyObs} {base : Drivers}
    {fd : Int} {t : Store}

def single (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request emptyObs)
    (minimum slice : Nat) (worker : Raw.Budget) (steps : Nat) : Option (PoolState emptyObs) := do
  let .handoff q := Dispatch.read bs a | none
  return advance (Clock.renew p a minimum slice worker) steps (Clock.pool q) q

theorem point (read : listen bs fd = some (p,r)) (same : agrees rs r.log)
    (yes : 0 ≤ fd) (fuel : turns fd ≤ n) (boot : Boot p (trial fd) f c t)
    (use : Profiles.Uses pick p base minimum worker (.renewable extra)) (i steps : Nat) :
    let x := input 0 n i
    let m := machine p x.budget (chosen pick n) (base emptyObs x)
    let q := checkpoint r rs 0 n i (chosen pick n) f t
    single bs p (packet pick n rs) minimum (extra+1) worker steps =
      some (advance m steps (Clock.pool q) q) ∧
      m = Clock.renew p (packet pick n rs) minimum (extra+1) worker := by
  have room : Entry.Transcript.allowance fd ≤ 38 := by
    simp [Entry.Transcript.allowance,Int.not_lt.mpr yes]
  have got : Dispatch.read bs (packet pick n rs) =
      .handoff (checkpoint r rs 0 n 38 (chosen pick n) f t) := arrived read same yes fuel room boot
  have stable : machine p (input 0 n i).budget (chosen pick n) (base emptyObs (input 0 n i)) =
      Clock.renew p (packet pick n rs) minimum (extra+1) worker := by
    rw [issued use n i rs]
    exact Clock.activeEntry (Nat.zero_lt_succ extra) i minimum p (packet pick n rs) worker
  dsimp only
  rw [stable,single,got]
  exact ⟨rfl,rfl⟩

def Unseen (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (minimum slice : Nat) (worker : Raw.Budget) (steps : Nat) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → 0 ≤ fd →
    ∀ n, turns fd ≤ n →
      let a := packet pick n rs
      (∀ s, Clock.setup bs a ≠ some (p,s)) →
      ∃ state, single bs p a minimum slice worker steps = some state ∧
        Duty (Clock.renew p a minimum slice worker) state

theorem unseen (use : Profiles.Uses pick p base minimum worker (.renewable extra)) :
    Answers.Missing pick bs p base steps ↔ Unseen pick bs p minimum (extra+1) worker steps := by
  constructor
  · intro all fd r read rs same yes n fuel
    dsimp only
    intro missing
    obtain ⟨_,_,_,_,g,c,t,boot,_⟩ := Entry.Transcript.listener read
    have room : Entry.Transcript.allowance fd ≤ 38 := by
      simp [Entry.Transcript.allowance,Int.not_lt.mpr yes]
    have safe := all fd r read rs same yes n 38 fuel room missing g c t boot
    obtain ⟨found,eq⟩ := point read same yes fuel boot use 38 steps
    refine ⟨_,found,?_⟩
    rw [← eq]
    exact safe
  intro all fd r read rs same yes n i fuel _ missing f c t boot
  obtain ⟨z,done,safe⟩ := all fd r read rs same yes n fuel missing
  obtain ⟨found,eq⟩ := point read same yes fuel boot use i steps
  cases Option.some.inj (done.symm.trans found)
  rw [← eq] at safe
  exact safe

#print axioms point
#print axioms unseen
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset
