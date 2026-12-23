import MultiFrameSufficient
import MultiFrameRestore

/-! The second well-formedness check can use the first input test.
Likewise, establishing the first snapshot after the grant gives a
premise for establishing the second. No snapshot equation is assumed
at its own preservation row. -/
namespace Makoto.S1.MultiFrame
open Projection

variable {q : Shape}

theorem room_of_valid (b : q.Bounded) (good : Valid q.declarations) : q.Room := by
  let τ := probe q 0 0 0 0 []
  have h : Holds τ q.entry := probe_entry b zero zero
  have rates := b.2.2.2.2.2.2
  simp only [Shape.declarations,valid_cons,valid_nil,and_true] at good
  have left : q.l + q.left < q.n0 := by
    have lt : (q.l : Int) + q.left < (τ.lists 0).length := (good.1 τ h).2
    rw [(old_snap h).1] at lt
    omega
  have pre : (read 0 q.left).eval τ 0 < ↑q.pre := by
    rw [show (read 0 q.left).eval τ 0 = 0 from old_left left]
    exact Int.ofNat_lt.mpr rates.1
  have lt : (q.l : Int) + q.right < (τ.lists 2).length :=
    (good.2.1 τ (holds_append.mpr ⟨h,Cross.holds_one.mpr pre⟩)).2
  rw [(old_snap h).2.1] at lt
  exact ⟨left,by omega⟩

theorem posts_of_valid (b : q.Bounded) (room : q.Room) (good : Valid q.exit) :
    q.pre ≤ q.post ∧ q.pre' ≤ q.post' := by
  simp only [Shape.exit,valid_cons,valid_nil,and_true] at good
  obtain ⟨pos,small,pos',small'⟩ := b.2.2.2.2.2.2
  constructor
  · apply Nat.le_of_not_lt
    intro bad
    let τ := probe q q.post 0 0 0 []
    have head : Holds τ (q.outer false) := probe_outer (k := 0) b room
      (by unfold Word; omega) zero (Int.ofNat_lt.mpr bad) (Int.ofNat_lt.mpr pos') (Nat.zero_le _)
    have final : (read 7 q.left).eval τ 0 < ↑q.post := good.1 τ head
    have eq : (read 7 q.left).eval τ 0 = ↑q.post := old_left room.1
    exact Int.lt_irrefl _ (eq ▸ final)
  apply Nat.le_of_not_lt
  intro bad
  let τ := probe q 0 q.post' 0 0 []
  have head : Holds τ (q.outer false) := probe_outer (k := 0) b room
    zero (by unfold Word; omega) (Int.ofNat_lt.mpr pos) (Int.ofNat_lt.mpr bad) (Nat.zero_le _)
  have final : (read 8 q.right).eval τ 0 < ↑q.post' := good.2 τ head
  have eq : (read 8 q.right).eval τ 0 = ↑q.post' := old_right room.2
  exact Int.lt_irrefl _ (eq ▸ final)

theorem Shape.necessary (bound : q.Bounded) (valid : Valid q.goals) : q.Safe := by
  simp only [goals,ArrayCall.valid_append] at valid
  obtain ⟨⟨⟨⟨⟨⟨_,decl⟩,out⟩,ins⟩,sum⟩,calls⟩,post⟩ := valid
  have room := room_of_valid bound decl
  simp only [outside,inside,ArrayCall.valid_append] at out ins
  have init := out.1.1.1
  have reset := ins.1.1.1
  have back := ins.1.2
  simp only [frames,valid_cons,valid_nil,and_true] at init reset back
  obtain ⟨pos,_,pos',_⟩ := bound.2.2.2.2.2.2
  refine ⟨room,?_,?_,?_,posts_of_valid bound room post⟩
  · have start := init.1 (probe q 0 0 0 0 []) (probe_init bound room zero zero
      (Int.ofNat_lt.mpr pos) (Int.ofNat_lt.mpr pos'))
    exact Int.ofNat_le.mp (show (↑q.m : Int) ≤ ↑q.u from start)
  · intro live
    have start := reset.1 (probe q 0 0 1 0 []) (probe_reset bound room (by decide) live)
    exact Int.ofNat_le.mp (show (↑q.m : Int) ≤ ↑q.v from start)
  intro live
  have fit := probe_fits bound room live sum calls
  refine ⟨fit,apart_of_all live fit ?_⟩
  intro k m lo hi lo' hi'
  have small : q.call.Fits q.sizes (base q k m) :=
    Dispatch.fits_mono fit (by unfold base span; omega)
  have h := trial_back bound room sum lo hi lo' hi' small
  let τ := trial q k m
  obtain ⟨less,_,_,first,_,_,second⟩ := back
  have ctx := holds_append.mpr ⟨h,Cross.holds_one.mpr (less τ h)⟩
  have left := first τ ctx
  exact trial_off room small left (second τ (holds_append.mpr ⟨ctx,Cross.holds_one.mpr left⟩))

theorem Shape.valid_iff (bound : q.Bounded) : Valid q.goals ↔ q.Safe :=
  ⟨Shape.necessary bound,Shape.sufficient bound⟩

end Makoto.S1.MultiFrame
