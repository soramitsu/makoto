import HostTypedStreamResult

/-! Fixed depth, unbounded steps. A running oracle has no terminal
    prefix, even one ending at a named language fault. Thus this
    distinction is about progress of the scheduler, not success. -/
namespace Makoto.S1.Cooperative.Network.Typed.Charge.Stream
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {c : Codes V} {s : System C V} {a : Answer V}
variable [DecidableEq V] {xs : List (Answer V)} {fid depth n m k : Nat} {seed : Seed}
    {read : Nat → Answer V}

def Forever (cur : Raw.Cursor C) (p : Schema.Program) (depth : Nat) (c : Codes V)
    (fid : Nat) (seed : Seed) (read : Nat → Answer V) :=
  ∀ n, (state cur p depth c fid seed read n).pool.stop = .live

theorem rate (openRun : Forever cur p depth c fid seed read) (n : Nat) :
    let z := state cur p depth c fid seed read n
    n ≤ 8*z.pool.spent+2 ∧ z.pool.spent ≤ n ∧ z.pool.next ≤ z.pool.spent+2 := by
  obtain ⟨limit,next,charge⟩ := Registry.Fuel.fromStart (openRun n)
  have work := charge 0
  rw [length] at work
  exact ⟨Nat.le_trans (Nat.le_add_left _ _) work,limit,next⟩

theorem foreverIff :
    Forever cur p depth c fid seed read ↔
    ∀ k, (result cur p depth c fid seed read k).pool.stop = .fault .steps := by
  constructor
  · intro openRun k
    apply (clock cur p depth c fid seed read (8*k+3) k).2.1.mpr
    have enough := (rate openRun (8*k+3)).1
    omega
  intro each n
  apply Classical.byContradiction
  intro done
  let w := (state cur p depth c fid seed read n).pool.spent
  have low := (atHalt done w).1.mp (each w)
  exact (Nat.lt_irrefl w) low

theorem beyond (openRun : Forever cur p depth c fid seed read) (k : Nat) :
    let h := 8*k+3
    let answers := history read h
    let out := result cur p depth c fid seed read k
    out.pool.stop = .fault .steps ∧ out.pool.spent = k + 1 ∧
    Cut cur p ⟨h,depth⟩ ⟨k,depth⟩ c (initial cur p fid seed) answers ∧
    Cut Raw.source p ⟨h,depth⟩ ⟨k,depth⟩ c (initial Raw.source p fid seed) answers := by
  have info := exactClock cur p ⟨k,depth⟩ c fid seed (history read (8*k+3))
  simp only [cost,length] at info
  have fault := foreverIff.mp openRun k
  have unpaid := info.2.2.1.mp fault
  exact ⟨fault,(if_neg (Nat.not_le_of_gt unpaid)).mp info.2.2.2⟩

def Settled (cur : Raw.Cursor C) (p : Schema.Program) (depth : Nat) (c : Codes V)
    (fid : Nat) (seed : Seed) (read : Nat → Answer V) (z : System C V) :=
  z.pool.stop ≠ .live ∧ z.pool.stop ≠ .fault .steps ∧
  (∀ n, 8*z.pool.spent+3 ≤ n → state cur p depth c fid seed read n = z) ∧
  ∀ k, (result cur p depth c fid seed read k = z ↔ z.pool.spent ≤ k) ∧
    ((result cur p depth c fid seed read k).pool.stop = .fault .steps ↔ k < z.pool.spent)

theorem settles (done : (state cur p depth c fid seed read n).pool.stop ≠ .live) :
    Settled cur p depth c fid seed read (state cur p depth c fid seed read n) := by
  let z := state cur p depth c fid seed read n
  have paid : z.pool.stop ≠ .fault .steps := funded _ _ _ _ _ _ _ _
  refine ⟨done,paid,?_,?_⟩
  · intro m long
    have same : result cur p depth c fid seed read z.pool.spent = z :=
      (atHalt done _).2 (Nat.le_refl _)
    have fine := recovered (show (result cur p depth c fid seed read z.pool.spent).pool.stop ≠
        .fault .steps from by rw [same];exact paid)
    have halt := fine.trans same
    exact (finalAt (show (state cur p depth c fid seed read (8*z.pool.spent+3)).pool.stop ≠
      .live by rw [halt];exact done) long).trans halt
  intro k
  obtain ⟨low,high⟩ := atHalt done k
  refine ⟨⟨fun same => ?_,high⟩,low⟩
  apply Nat.le_of_not_gt
  intro small
  have failed := low.mpr small
  rw [same] at failed
  exact paid failed

theorem unique {t : System C V} (h : Settled cur p depth c fid seed read s)
    (j : Settled cur p depth c fid seed read t) : s = t := by
  let k := max s.pool.spent t.pool.spent
  exact ((h.2.2.2 k).1.mpr (Nat.le_max_left _ _)).symm.trans
    ((j.2.2.2 k).1.mpr (Nat.le_max_right _ _))

theorem alternatives (cur : Raw.Cursor C) (p : Schema.Program) (depth : Nat) (c : Codes V)
    (fid : Nat) (seed : Seed) (read : Nat → Answer V) :
    (Forever cur p depth c fid seed read ∧ ∀ z, ¬Settled cur p depth c fid seed read z) ∨
    (¬Forever cur p depth c fid seed read ∧ ∃ z, Settled cur p depth c fid seed read z) := by
  by_cases all : Forever cur p depth c fid seed read
  · refine .inl ⟨all,?_⟩
    intro z final
    apply final.1
    exact (final.2.2.1 _ (Nat.le_refl _)) ▸ all _
  refine .inr ⟨all,?_⟩
  obtain ⟨n,done⟩ := Classical.not_forall.mp all
  exact ⟨_,settles done⟩

#print axioms rate
#print axioms foreverIff
#print axioms beyond
#print axioms settles
#print axioms unique
#print axioms alternatives
end Makoto.S1.Cooperative.Network.Typed.Charge.Stream
