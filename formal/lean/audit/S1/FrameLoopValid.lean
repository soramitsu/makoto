import FrameLoopSufficient
import FrameLoopRestore

/-! The maximal index probes the specification reads first. Every
subsequent use of those reads occurs after proving the array bound. -/
namespace Makoto.S1.FrameLoop
open Projection

variable {q : Shape}

theorem Shape.necessary (bound : q.Bounded) (valid : Valid q.goals) : q.Safe := by
  simp only [goals,ArrayCall.valid_append] at valid
  obtain ⟨⟨⟨_,checks⟩,callOk⟩,post⟩ := valid
  simp only [Shape.checks,valid_cons,valid_nil,and_true] at checks
  obtain ⟨wf,_,entry,_,_,_,_,_,_,_,_,inv,_⟩ := checks
  have z : Word 8 0 := by unfold Word; decide
  have room : q.l + q.offset < Forest.size q.sizes q.root := by
    have h := wf (probe q 0 0 []) (probe_entry bound z)
    change _ ∧ (↑q.l : Int) + ↑q.offset < ((probe q 0 0 []).lists q.root).length at h
    rw [old_bytes,List.length_replicate] at h
    omega
  have zero : (0 : Int) < ↑q.pre := Int.ofNat_lt.mpr bound.2.2.2.2.2.1
  refine ⟨room,?_,?_,?_⟩
  · have start := entry (probe q 0 0 []) (probe_init bound room z zero)
    exact Int.ofNat_le.mp (show (↑q.m : Int) ≤ ↑q.cap from start)
  · intro cap
    have fit := probe_fits bound room cap callOk
    have back := trial_back bound room cap fit
    refine ⟨fit,trial_off room fit (inv (trial q) ?_)⟩
    exact holds_append.mpr ⟨back,Cross.holds_one.mpr
      (active (holds_append.mp back).1).2.2.2.1⟩
  apply Nat.le_of_not_lt
  intro bad
  have ok : Word 8 q.post := by
    have := bound.2.2.2.2.2.2.2
    unfold Word
    omega
  let τ := probe q q.post 0 []
  have cut : Holds τ (q.head false) :=
    probe_head (k := 0) bound room ok (Int.ofNat_lt.mpr bad) (Nat.zero_le _)
  have eq : (q.read (cursor.root q.root)).eval τ 0 = (q.read q.root).eval τ 0 :=
    (head_iff.mp cut).2.1
  have final : (q.read (cursor.root q.root)).eval τ 0 < ↑q.post := (valid_cons.mp post).1 τ cut
  rw [eq,show (q.read q.root).eval τ 0 = ↑q.post from load_old room] at final
  exact Int.lt_irrefl _ final

theorem Shape.valid_iff (bound : q.Bounded) : Valid q.goals ↔ q.Safe :=
  ⟨Shape.necessary bound,Shape.sufficient bound⟩

end Makoto.S1.FrameLoop
