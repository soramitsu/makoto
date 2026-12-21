import BlendRunCode
import SignedSliceRun

/-! The two casts into i64, product and addition must each fit before
converting the new index back to usize. The arithmetic cannot modify
the caller's arguments, the arrays or any reserved owning slot. -/
namespace Makoto.S1.Blend
open Forest (Roots State Delta)
open SignedSlice (put atU)

variable {s : Frame} {src dst k l h : Nat} {i j : Int}

theorem toSigned (site dst : Nat) (src : s k = some (.num .usize l))
    (fit : SignedScale.Word l) :
    execute ⟨6,site⟩ s (.bind dst (.cast (.copy k) .i64 false)) = .ok (put s dst l) := by
  simp only [execute,eval,Forest.copied src,need,Bind.bind,Except.bind,put,
    Value.num,checked,if_pos (show Ty.i64.Fits l from fit)]
  rfl

private theorem copied (slot : s k = some (.num .i64 i)) :
    operand s (.copy k) = some (.num .i64 i,s) := by
  simp [operand,readSlot,slot,Value.num,Value.allowed,guard]

theorem multiply (site dst : Nat) (a : s l = some (.num .i64 i))
    (b : s h = some (.num .i64 j)) (fit : SignedScale.Word (i*j)) :
    execute ⟨6,site⟩ s (.bind dst (.binary .mul (.copy l) (.copy h))) = .ok (put s dst (i*j)) := by
  simp only [execute,eval,copied a,copied b,need,Bind.bind,Except.bind]
  change (do
    let (x,t) ← (do
      let z ← checked ⟨6,site⟩ .i64 (i*j)
      pure (Value.scalar z,s))
    pure (setSlot t dst (some x))) = _
  rw [checked,if_pos (show Ty.i64.Fits (i*j) from fit)]
  rfl

theorem add (site dst : Nat) (a : s l = some (.num .i64 i))
    (b : s h = some (.num .i64 j)) (fit : SignedScale.Word (i+j)) :
    execute ⟨6,site⟩ s (.bind dst (.binary .add (.copy l) (.copy h))) = .ok (put s dst (i+j)) := by
  simp only [execute,eval,copied a,copied b,need,Bind.bind,Except.bind]
  change (do
    let (x,t) ← (do
      let z ← checked ⟨6,site⟩ .i64 (i+j)
      pure (Value.scalar z,s))
    pure (setSlot t dst (some x))) = _
  rw [checked,if_pos (show Ty.i64.Fits (i+j) from fit)]
  rfl

set_option maxHeartbeats 1200000 in
theorem prepare_ok {ns : List Nat} {a : Roots} {f u cap : Nat} {c : Int}
    {band : Band} {b : SignedSlice.Bounds} (site : Nat)
    (fit : band.Fits cap b) (parent : band.Has k) (count : u < cap) (factor : b.Has c)
    (state : State ns s a) (idx : s src = some (.num .usize k))
    (val : s dst = some (.num .usize u)) (arg : s (ns.length+3+f) = some (.num .i64 c))
    (low : ns.length+3+f < dst) :
    ∃ t, prepare ns.length f src dst site s = .ok t ∧
      t (dst+7) = some (.num .usize (index k u c)) ∧
      (band.next cap b).Has (index k u c) ∧ State ns t a ∧
      Delta ns.length (dst+3) (dst+8) s t := by
  obtain ⟨pk,cu,prod,sum,pos,inside⟩ := Band.eval fit parent count factor
  let p := put s (dst+3) k
  let d := put p (dst+4) u
  let w := put d (dst+5) (↑u*c)
  let z := put w (dst+6) (↑k+↑u*c)
  let out := atU z (dst+7) (index k u c)
  have counter : p dst = some (.num .usize u) := (slot_frame _ _ (by omega)).trans val
  have scale : d (ns.length+3+f) = some (.num .i64 c) :=
    (slot_frame _ _ (by omega)).trans ((slot_frame _ _ (by omega)).trans arg)
  have saved : w (dst+3) = some (.num .i64 k) :=
    (slot_frame _ _ (by omega)).trans ((slot_frame _ _ (by omega)).trans (if_pos rfl))
  have mul := multiply (l := dst+4) (site+7) (dst+5) (if_pos rfl) scale prod
  have plus := add (h := dst+5) (site+8) (dst+6) saved (if_pos rfl) sum
  have cast := SignedSlice.cast_ok (s := z) (k := dst+6) (site+9) (dst+7)
    (if_pos rfl) pos (by unfold SignedScale.Word at sum; omega)
  refine ⟨out,?_,if_pos rfl,inside,?_,?_⟩
  · have c1 := toSigned (site+5) (dst+3) idx pk
    have c2 := toSigned (site+6) (dst+4) counter cu
    dsimp only [z,w,d,p] at c2 mul plus cast
    simp only [prepare,c1,c2,mul,plus,cast,Bind.bind,Except.bind]
    rfl
  · exact ((((state.slot _ (by omega)).slot _ (by omega)).slot _ (by omega)).slot _
      (by omega)).slot _ (by omega)
  exact (Delta.slot s _ (by omega) (by omega)).trans ((Delta.slot p _ (by omega) (by omega)).trans
    ((Delta.slot d _ (by omega) (by omega)).trans ((Delta.slot w _ (by omega) (by omega)).trans
      (Delta.slot z _ (by omega) (by omega)))))

end Makoto.S1.Blend
