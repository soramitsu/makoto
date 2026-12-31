import HostTypedHeightPrefix
import HostTypedStreamCursors

/-! Use one oracle and let both budgets vary. Either every invocation
    exhausts a resource, or all sufficiently funded calls agree on a
    single state with a least depth and a least step allowance. -/
namespace Makoto.S1.Cooperative.Network.Typed.Charge.Height
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {c : Codes V} {s : System C V} {a : Answer V} {k n d : Nat}
variable [DecidableEq V] {fid : Nat} {seed : Seed} {read : Nat → Answer V}

def atTime (cur : Raw.Cursor C) (p : Schema.Program) (c : Codes V)
    (fid : Nat) (seed : Seed) (read : Nat → Answer V) (n : Nat) :=
  target cur p c fid seed (Stream.history read n)

def invoke (cur : Raw.Cursor C) (p : Schema.Program) (c : Codes V)
    (fid : Nat) (seed : Seed) (read : Nat → Answer V) (b : Raw.Budget) :=
  Stream.result cur p b.depth c fid seed read b.steps

def Stable (cur : Raw.Cursor C) (p : Schema.Program) (c : Codes V)
    (fid : Nat) (seed : Seed) (read : Nat → Answer V) (r : Nat × System C V) :=
  Clear r.2 ∧ r.2.pool.stop ≠ .live ∧
  ∀ b, let out := invoke cur p c fid seed read b
       (Clear out ↔ Room r b) ∧ (out = r.2 ↔ Room r b)

theorem found (done : (atTime cur p c fid seed read n).2.pool.stop ≠ .live) :
    Stable cur p c fid seed read (atTime cur p c fid seed read n) := by
  refine ⟨clear _ _ _ _ _ _,done,?_⟩
  intro b
  let m := max n (8*b.steps+3)
  obtain ⟨ys,eq⟩ := Stream.extension read (Nat.le_max_left n (8*b.steps+3))
  have endAt : target cur p c fid seed (Stream.history read m) =
      atTime cur p c fid seed read n := by
    unfold m
    rw [eq]
    exact terminal done _
  have same := Stream.sufficient (m := m) (k := b.steps) (Nat.le_max_right _ _)
    cur p b.depth c fid seed read []
  rw [List.append_nil] at same
  have both := joint cur p b c fid seed (Stream.history read m)
  have hit : run cur p b c (initial cur p fid seed) (Stream.history read m) =
      invoke cur p c fid seed read b := same
  rw [hit,endAt] at both
  exact both

theorem unique {r t : Nat × System C V}
    (one : Stable cur p c fid seed read r) (two : Stable cur p c fid seed read t) :
    r = t := by
  have run := (one.2.2 (least r)).2.mpr (enough r)
  have paid := (two.2.2 (least r)).1.mp ((one.2.2 (least r)).1.mpr (enough r))
  have other := (one.2.2 (least t)).1.mp ((two.2.2 (least t)).1.mpr (enough t))
  exact Prod.ext (Nat.le_antisymm other.1 paid.1)
    (run.symm.trans ((two.2.2 (least r)).2.mpr paid))

theorem rate (live : (atTime cur p c fid seed read n).2.pool.stop = .live) :
    n ≤ 8*(atTime cur p c fid seed read n).2.pool.spent+2 := by
  let r := atTime cur p c fid seed read n
  have same : run cur p (least r) c (initial cur p fid seed) (Stream.history read n) = r.2 :=
    paid _ _ _ _ _ _
  have running : (run cur p (least r) c (initial cur p fid seed) (Stream.history read n)).pool.stop =
      .live := by rw [same];exact live
  have limit := (Registry.Fuel.fromStart running).2.2 0
  rw [same,Stream.length] at limit
  exact Nat.le_trans (Nat.le_add_left _ _) limit

theorem alternative (cur : Raw.Cursor C) (p : Schema.Program) (c : Codes V)
    (fid : Nat) (seed : Seed) (read : Nat → Answer V) :
    ((∀ n, (atTime cur p c fid seed read n).2.pool.stop = .live) ∧
      ∀ b, ¬Clear (invoke cur p c fid seed read b)) ∨
    ∃ r, Stable cur p c fid seed read r := by
  by_cases active : ∀ n, (atTime cur p c fid seed read n).2.pool.stop = .live
  · refine .inl ⟨active,?_⟩
    intro b ok
    let xs := Stream.history read (8*b.steps+3)
    obtain ⟨fits,same⟩ := joint cur p b c fid seed xs
    have hit := same.mpr (fits.mp ok)
    have done := Stream.stops cur p b.depth c fid seed read b.steps
    exact done (congrArg (fun z => z.pool.stop) hit |>.trans (active _))
  obtain ⟨n,done⟩ := Classical.not_forall.mp active
  exact .inr ⟨_,found done⟩

#print axioms found
#print axioms unique
#print axioms rate
#print axioms alternative
end Makoto.S1.Cooperative.Network.Typed.Charge.Height
