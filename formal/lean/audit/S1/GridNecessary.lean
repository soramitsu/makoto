import GridReach
import GridSufficient
import ForestPosts

/-! The threshold itself always selects the second arm. A zero byte
selects the first for any positive threshold. Each reachable arm can
therefore be tested at each pair of cuts, even on a shared-only root. -/
namespace Makoto.S1.Grid
open Projection
open Forest (size Cursor)
open Multi (envOf full fills_append)
open Chain (pick)

variable {q : Shape} {n k x : Nat} {g : Call} {s : Cursor} {b : Bool}

theorem probe_arm (bound : q.Bounded) (hn : n < q.v) (hk : k < q.w)
    (valid : GuardValid q) (small : x < 256) (flag : decide (x < q.threshold) = b)
    (ord : g.Bounded q.sizes.length) (roots : s.root = q.startCursor.root)
    (base : s.base = q.innerSlot+8)
    (good : Valid (g.rows s q.sizes.length (q.outerSlot+3) (q.innerSlot+3) q.armVars (q.arm b))) :
    q.index.atPoint n k < size q.sizes q.root ∧ g.Fits q.sizes n k := by
  let xs := q.bodyCells x n k ++ guardCells (q.index.atPoint n k) x b
  let ρ := envOf (xs ++ g.probe n k)
  obtain ⟨before,calls⟩ := fills_append.mp (full (xs ++ g.probe n k))
  rw [Nat.zero_add,show xs.length = s.base by simp [xs,body_width,guardCells,base]] at calls
  rw [fills_append,Nat.zero_add,body_width] at before
  obtain ⟨idx,arm,pt,zero,lens⟩ := guard_model (ρ := pick ρ s.base) bound small hn hk valid flag
    before.1 before.2
  exact ⟨idx,Call.rows_necessary ord good arm pt zero (by rw [roots]; exact lens) calls⟩

theorem entry_limits (bound : q.Bounded) (control : Valid q.control) :
    q.l ≤ q.v ∧ (0 < q.v → q.m ≤ q.w) := by
  have enter := (valid_cons.mp control).1
  have reset := (valid_cons.mp (valid_cons.mp (valid_cons.mp
    (valid_cons.mp (valid_cons.mp control).2).2).2).2).1
  constructor
  · obtain ⟨h,val,_⟩ := first_model bound (by decide : 0 < 256) (full (q.first 0))
    have le : (envOf (q.first 0)).ints (q.sizes.length+3) ≤ ↑q.v := enter _ h
    rw [val] at le
    exact Int.ofNat_le.mp le
  · intro pos
    obtain ⟨h,_,val⟩ := reset_model bound (by decide : 0 < 256) pos (full (q.resetCells 0 0))
    have le : (envOf (q.resetCells 0 0)).ints (q.outerSlot+4) ≤ ↑q.w := reset _ h
    rw [val] at le
    exact Int.ofNat_le.mp le

def Shape.armRows (q : Shape) (g : Call) (s : Cursor) (b : Bool) :=
  g.rows s q.sizes.length (q.outerSlot+3) (q.innerSlot+3) q.armVars (q.arm b)

theorem branch_checks (valid : Valid q.core) :
    Valid q.control ∧ Valid (q.armRows q.yes q.startCursor true) ∧
      Valid (q.armRows q.no q.otherCursor false) := by
  have h : Valid (q.control ++ (q.armRows q.yes q.startCursor true ++
      q.armRows q.no q.otherCursor false)) := (ArrayCall.valid_append.mp valid).2
  rw [ArrayCall.valid_append,ArrayCall.valid_append] at h
  exact h

theorem both_arms (bound : q.Bounded) (guardOk : GuardValid q)
    (left : Valid (q.armRows q.yes q.startCursor true))
    (right : Valid (q.armRows q.no q.otherCursor false)) (hn : n < q.v) (hk : k < q.w) :
    q.Fits n k := by
  have ord := bound.2.2.2.2.2.2.2
  have no := probe_arm (s := q.otherCursor) (g := q.no) (b := false) bound hn hk guardOk
    ord.1 (by simp) ord.2.2.1 rfl rfl right
  refine ⟨no.1,fun pos => ?_,no.2⟩
  exact (probe_arm (s := q.startCursor) (g := q.yes) (b := true) bound hn hk guardOk
    (by decide : 0 < 256) (decide_eq_true pos) ord.2.1 rfl rfl left).2

theorem Shape.necessary (bound : q.Bounded) (valid : Valid q.core) : q.Safe := by
  have rows := branch_checks valid
  have limits := entry_limits bound rows.1
  exact ⟨limits.1,limits.2,fun _ hn _ hk =>
    both_arms bound (guard_valid rows.1) rows.2.1 rows.2.2 hn hk⟩

theorem Shape.iff_safe (bound : q.Bounded) : Valid q.core ↔ q.Safe :=
  ⟨necessary bound,sufficient bound⟩

theorem Shape.exit_iff (bound : q.Bounded) : Valid q.exit ↔ q.PostsOK := by
  let view : Forest.Shape := ⟨q.sizes,.straight 0,.done,q.posts⟩
  apply Forest.posts_iff (q := view) (post_roots bound)
  · exact ⟨_,(outer_model bound (by decide : 0 < 256) (Nat.zero_le q.v)
      (full (q.outerCells 0 0))).1⟩
  intro ρ h
  obtain ⟨start,cut⟩ := holds_append.mp (holds_append.mp h).1
  exact (cutFacts_iff.mp cut).lengths (setup_iff.mp start).1.1

end Makoto.S1.Grid
