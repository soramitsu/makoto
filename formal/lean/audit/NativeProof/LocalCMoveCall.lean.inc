import LocalCMoveArgs
import LocalCCalloc

/-!
The operand prefix is part of the evaluation, not a tuple supplied to
a library contract. Both executions evaluate the operands in their own
byte map. The retained argument order is fixed for each paired run.
The callbacks may use all evaluated arguments and captured metadata.
-/
namespace NativeProof.LocalCMoveCall
open LocalCFrame (Memory Visible Agree covered install)
open LocalCEvaluation (Tree Eval Event Policy Files Inserts Ready matchesFiles)
open LocalCMove (Observer Valid Readable)
open LocalCTest (Order Read Twin word)
open LocalCMoveArgs (Args ShiftSlots GrowthSlots Emits loads)

structure Callbacks where
  before : Args → Observer
  after : Args → Observer

-- The output and sampling code must be transparent for every continuation,
-- including hypothetical answers to earlier pointer loads. Successful
-- execution of that code is only needed on the actual operands.
structure Private (v : Visible) (cb : Callbacks) : Prop where
  pre : ∀ q, Inserts v (.done ()) (cb.before q q.src q.width)
  post : ∀ q, Inserts v (.done ()) (cb.after q q.dst q.width)

structure Safe (p : Policy) (cb : Callbacks) (q : Args) : Prop where
  start : ∀ m f, Readable m q.src q.width → Ready p (cb.before q q.src q.width) m f
  finish : ∀ m f, Readable m q.dst q.width → Ready p (cb.after q q.dst q.width) m f

-- Disallow a library access to private observer storage in either tree.
-- This test is discharged on the evaluated operands by the allocation
-- and subrange proofs. It doesn't inspect any source or destination byte.
def visible (v : Visible) (q : Args) :=
  covered v ⟨q.src,q.width⟩ true && covered v ⟨q.dst,q.width⟩ true

def plain (v : Visible) (q : Args) : Tree LocalCFrame.Effect :=
  if visible v q then LocalCMove.original q.dst q.src q.width q.overlap else .stop

def observed (v : Visible) (cb : Callbacks) (q : Args) : Tree LocalCFrame.Effect :=
  if visible v q then
    LocalCMove.instrumented (cb.before q) (cb.after q) q.dst q.src q.width q.overlap
  else .stop

variable {v : Visible} {m t : Memory} {p : Policy} {f g : Files}
    {cb : Callbacks} {r : Read Args} {q : Args} {ps : List Nat}

theorem visible_iff :
    visible v q = true ↔ LocalCMove.Public v q.src q.width ∧ LocalCMove.Public v q.dst q.width := by
  simp only [visible, Bool.and_eq_true, LocalCFrame.covered_iff, LocalCFrame.inside]
  constructor
  · rintro ⟨left,right⟩
    exact ⟨fun i hi => left _ (by omega), fun i hi => right _ (by omega)⟩
  · rintro ⟨left,right⟩
    constructor
    · intro i hi
      simpa only [Nat.add_sub_of_le hi.1] using left (i-q.src) (by omega)
    · intro i hi
      simpa only [Nat.add_sub_of_le hi.1] using right (i-q.dst) (by omega)

theorem inserts (same : Twin v r r) (hooks : Private v cb) :
    Inserts v (r.emit v (plain v)) (r.emit v (observed v cb)) := by
  apply same
  rintro a _ rfl
  unfold plain observed
  split
  · rename_i condition
    obtain ⟨src,dst⟩ := visible_iff.mp condition
    exact LocalCMove.inserts src dst (hooks.pre a) (hooks.post a)
  · exact .stop

-- Same ordered loads, primitive result, before-image, writes, and
-- final visible map, even when the destination overlaps the source.
def Preserved (p : Policy) (v : Visible) (m t : Memory) (f g : Files)
    (cb : Callbacks) (r : Read Args) (q : Args) (ps : List Nat) : Prop :=
  let a := LocalCFrame.Action.move q.dst q.src q.width q.overlap
  let e := LocalCMove.effect m q.dst q.src q.width q.overlap
  let final := install m a e
  let events := loads m ps ++ [Event.access a e]
  let left := r.emit v (plain v)
  let right := r.emit v (observed v cb)
  Inserts v left right ∧ Ready p right t g ∧ e.result = .address q.dst ∧
  Eval p left m f e final f events ∧
  ∃ u h, Eval p right t g e u h events ∧ Agree v final u ∧ matchesFiles f h

theorem call (mem : Agree v m t) (io : matchesFiles f g)
    (same : Twin v r r) (arguments : Emits v m r q ps)
    (valid : Valid v m q.dst q.src q.width q.overlap)
    (hooks : Private v cb) (safe : Safe p cb q) :
    Preserved p v m t f g cb r q ps := by
  have selected : visible v q = true := visible_iff.mpr ⟨valid.source, valid.target⟩
  obtain ⟨answer, raw, u, h, run, agree, files⟩ := LocalCMove.execute valid mem io
    (hooks.pre q) (hooks.post q) (safe.start t g) safe.finish
  have added := inserts same hooks
  have whole := arguments (observed v cb) mem (by
    rw [observed, if_pos selected]
    exact run)
  exact ⟨added, LocalCEvaluation.necessary added whole, answer,
    arguments (plain v) (fun _ _ => rfl) (by rw [plain, if_pos selected]; exact raw),
    u, h, whole, agree, files⟩

theorem shift {x : ShiftSlots} {header base : Nat} {len cap pos : UInt64} (o : Order)
    (mem : Agree v m t) (io : matchesFiles f g)
    (ptr : word v m x.v0 8 = some header) (data : word v m header 8 = some base)
    (length : word v m (header+8) 8 = some len.toNat) (index : word v m x.index 8 = some pos.toNat)
    (a : LocalCMoveSites.Allocation v m base (cap.toNat*48))
    (items : Readable m base (len.toNat*48)) (hit : pos < len)
    (room : len ≤ cap) (limit : cap ≤ 8)
    (hooks : Private v cb) (safe : Safe p cb (LocalCMoveArgs.shiftArgs base len pos)) :
    Preserved p v m t f g cb (LocalCMoveArgs.shift o x)
      (LocalCMoveArgs.shiftArgs base len pos) (LocalCMoveArgs.shiftLoads o x header) :=
  call mem io (LocalCMoveArgs.shiftTwin o x)
    (LocalCMoveArgs.shiftEval o ptr data length index)
    (LocalCMoveSites.shift a items hit room limit) hooks safe

-- The caller stores the returned pointer into q and initializes bookkeeping
-- between calloc and this call. Only the two allocation ranges must be
-- unchanged across that setup. No separation of operand slots is required.
theorem growth {x : GrowthSlots} {d s : Nat} {oldSize newSize : UInt64} (o : Order)
    (mem : Agree v m t) (io : matchesFiles f g)
    (dest : word v m x.q 8 = some d) (src : word v m x.p 8 = some s)
    (old : word v m x.old 8 = some oldSize.toNat) (fresh : word v m x.fresh 8 = some newSize.toNat)
    {prior : Memory} (nonempty : 0 < oldSize.toNat)
    (a : LocalCMoveSites.Allocation v prior s oldSize.toNat)
    (items : Readable prior s oldSize.toNat)
    (grant : LocalCCalloc.Grant v prior d newSize.toNat) (limit : newSize ≤ 384)
    (priorBytes : ∀ i, i < oldSize.toNat → m (s+i) = prior (s+i))
    (newBytes : ∀ i, i < newSize.toNat → m (d+i) = LocalCCalloc.granted prior d newSize.toNat (d+i))
    (hooks : Private v cb) (safe : Safe p cb (LocalCMoveArgs.growthArgs d s oldSize newSize)) :
    Preserved p v m t f g cb (LocalCMoveArgs.growth o x)
      (LocalCMoveArgs.growthArgs d s oldSize newSize) (LocalCMoveArgs.growthLoads o x oldSize newSize) := by
  have valid := LocalCCalloc.growth nonempty a items grant limit
  apply call mem io (LocalCMoveArgs.growthTwin o x)
    (LocalCMoveArgs.growthEval o dest src old fresh) _ hooks safe
  obtain ⟨lhs,rhs⟩ := LocalCMoveSites.widthBounds oldSize newSize
  refine {valid with input := ?_, output := ?_}
  · intro i hi
    have inside := Nat.lt_of_lt_of_le hi lhs
    change ∃ b, m (s+i) = .byte b
    rw [priorBytes i inside]
    exact items i inside
  · intro i hi
    change m (d+i) ≠ .freed
    rw [newBytes i (Nat.lt_of_lt_of_le hi rhs)]
    exact valid.output i hi

private def ascending : Order := fun _ => ⟨0,0,false⟩
private def descending : Order := fun _ => ⟨3,2,true⟩

private def memory : Memory := fun i =>
  if i = 1 then .byte 32 else if i = 9 then .byte 1
  else if i = 32 then .byte 128 else if i = 40 then .byte 2
  else if (1 ≤ i ∧ i < 17) ∨ (32 ≤ i ∧ i < 48) then .byte 0 else .freed

-- At the last entry the address expression produces the one-past
-- source. No backing byte is needed to evaluate the three arguments.
theorem controls :
    let x : ShiftSlots := ⟨1,9⟩
    let y : GrowthSlots := ⟨1,9,17,25⟩
    let all : Visible := fun _ => true
    LocalCMoveArgs.shiftLoads ascending x 32 = [1,32,9,1,32,9,1,40,9] ∧
    LocalCMoveArgs.shiftLoads descending x 32 = [9,1,40,9,1,32,9,1,32] ∧
    LocalCMoveArgs.growthLoads ascending y 48 96 = [1,9,17,25,17] ∧
    LocalCMoveArgs.growthLoads descending y 48 48 = [25,17,25,9,1] ∧
    (LocalCMoveArgs.shift ascending x).val all memory = some ⟨176,224,0,true⟩ ∧
    (LocalCMoveArgs.shift descending x).val all memory = some ⟨176,224,0,true⟩ ∧
    (LocalCMoveArgs.shift ascending x).val (fun i => i != 40) memory = none ∧
    (LocalCMoveArgs.shift ascending x).val all (fun i => if i = 33 then .uninit else memory i) = none := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``visible_iff
  checkNativeProofAxioms ``inserts
  checkNativeProofAxioms ``call
  checkNativeProofAxioms ``shift
  checkNativeProofAxioms ``growth
  checkNativeProofAxioms ``controls

end NativeProof.LocalCMoveCall
