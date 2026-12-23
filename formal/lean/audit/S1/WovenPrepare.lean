import WovenAttempt
import SignedTreeEval

/-! The signed operations run unconditionally on each visit. Both
endpoint casts precede the first allocation attempt. -/
namespace Makoto.S1.Woven
open Forest (Roots State Delta)
open SignedSlice (atU put)

def Shape.prepare (q : Shape) (s : Frame) : Except Fault Frame := do
  let n := q.n
  let t ← execute ⟨6,10⟩ s (.bind (n+10) (.cast (.copy (n+4)) .i64 false))
  let u ← execute ⟨6,11⟩ t (.bind (n+11) (.cast (.copy (n+7)) .i64 false))
  let v ← execute ⟨6,12⟩ u (.bind (n+12) (.binary .sub (.copy (n+10)) (.copy (n+11))))
  let w ← execute ⟨6,13⟩ v (.bind (n+13) (.binary .add (.copy (n+12)) (.copy (n+3))))
  let r ← execute ⟨6,14⟩ w (.bind (n+14) (.cast (.copy (n+13)) .usize false))
  execute ⟨6,15⟩ r (.bind (n+15) (.cast (.copy (n+3)) .usize false))

variable {q : Shape} {s : Frame} {a : Roots} {i j : Nat} {c k : Int}

theorem Room.fits64 (r : Room q k) (b : q.Bounded) : k.toNat < 2^64 := by
  have := r.word b
  unfold Projection.Word at this
  omega

set_option maxHeartbeats 1500000 in
theorem prepare_ok (b : q.Bounded) (lt : i < q.u) (le : j < q.v)
    (first : Room q (place i j c)) (second : Room q c)
    (base : State q.sizes s a) (outer : s (q.n+4) = some (.num .usize i))
    (inner : s (q.n+7) = some (.num .usize j)) (bias : s (q.n+3) = some (.num .i64 c)) :
    ∃ t, q.prepare s = .ok t ∧ State q.sizes t a ∧
      t (q.n+14) = some (.num .usize (place i j c).toNat) ∧
      t (q.n+15) = some (.num .usize c.toNat) ∧ Delta 0 (q.n+10) q.first s t := by
  let n := q.n
  let t := put s (n+10) i
  let u := put t (n+11) j
  let v := put u (n+12) (↑i-j)
  let w := put v (n+13) (place i j c)
  let r := atU w (n+14) (place i j c).toNat
  let z := atU r (n+15) c.toNat
  have caps := And.intro b.2.2.1 b.2.2.2.1
  have h₀ := Blend.toSigned 10 (n+10) outer (by unfold SignedScale.Word; omega)
  have h₁ := Blend.toSigned 11 (n+11) (s := t) (k := n+7) (l := j)
    ((slot_frame _ _ (by omega)).trans inner) (by unfold SignedScale.Word; omega)
  have h₂ := SignedTree.subtract 12 (n+12) (s := u) (k := n+10) (l := n+11)
    (x := i) (y := j) ((slot_frame _ _ (by omega)).trans (if_pos rfl)) (if_pos rfl)
    (by unfold SignedScale.Word; omega)
  have copy : r (n+3) = some (.num .i64 c) := by
    simp [r,w,v,u,t,atU,put,setSlot,n,bias]
  have h₃ := Blend.add 13 (n+13) (s := v) (by
    exact show v (n+12) = some (.num .i64 (↑i-j)) from if_pos rfl)
    (show v (n+3) = some (.num .i64 c) by simp [v,u,t,put,setSlot,n,bias]) (first.small b)
  have h₄ := SignedSlice.cast_ok 14 (n+14)
    (show w (n+13) = some (.num .i64 (place i j c)) from if_pos rfl) first.nonneg (first.fits64 b)
  have h₅ := SignedSlice.cast_ok 15 (n+15) copy second.nonneg (second.fits64 b)
  have delta : Delta 0 (n+10) (n+16) s z :=
    (Delta.slot s _ (by omega) (by omega)).trans ((Delta.slot t _ (by omega) (by omega)).trans
      ((Delta.slot u _ (by omega) (by omega)).trans ((Delta.slot v _ (by omega) (by omega)).trans
        ((Delta.slot w _ (by omega) (by omega)).trans (Delta.slot r _ (by omega) (by omega))))))
  refine ⟨z,?_,base.agree fun _ _ => delta.off _ (by omega) (by unfold n Shape.n; omega),
    (slot_frame _ _ (by omega)).trans (if_pos rfl),if_pos rfl,delta⟩
  dsimp only [r,w,v,u,t,n,place] at h₀ h₁ h₂ h₃ h₄ h₅
  simp only [Shape.prepare,h₀,h₁,h₂,h₃,h₄,h₅,Bind.bind,Except.bind]
  rfl

end Makoto.S1.Woven
