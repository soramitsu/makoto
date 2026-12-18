import LocalCGrammar
import LocalCMoveCall

/-!
Concrete wrapped calls after evaluation of their actual C arguments.
The operand tags identify the two productions of LocalCGrammar. The
successful branch at those operands is precisely the grammar's wrapper
body. The observer hypotheses of LocalCMoveCall are discharged here.
-/
namespace NativeProof.LocalCTransferCall
open LocalCFrame (Memory Visible Agree)
open LocalCEvaluation (Policy Files matchesFiles)
open LocalCMove (Readable Valid)
open LocalCMoveArgs (Args ShiftSlots GrowthSlots)
open LocalCMoveCall (Callbacks Private Safe Preserved observed)
open LocalCTest (Order Read word)
open LocalCGrammar (Site operational)
open LocalCTransferLog (Clock ValidClock)

def callbacks (c : Clock) : Callbacks where
  before := fun q => LocalCTransferLog.before LocalCHex.hex c q.overlap
  after := fun _ => LocalCTransferLog.after LocalCHex.hex c

def site (q : Args) : Site := if q.overlap then .shift else .growth

def PreservedAt (p : Policy) (v : Visible) (m t : Memory) (f g : Files) (c : Clock)
    (whereAt : Site) (r : Read Args) (q : Args) (ps : List Nat) : Prop :=
  site q = whereAt ∧
  observed v (callbacks c) q = operational LocalCHex.body whereAt c q.dst q.src q.width ∧
  Preserved p v m t f g (callbacks c) r q ps

variable {v : Visible} {m t : Memory} {f g : Files} {c : Clock} {q : Args}

theorem privateCalls (v : Visible) (c : Clock) : Private v (callbacks c) where
  pre q := LocalCTransferLog.beginInserts LocalCHex.inserted true
  post q := LocalCTransferLog.endInserts LocalCHex.inserted c.tick (LocalCTransferLog.save c q.width true) true

theorem wrapper (c : Clock) (valid : Valid v m q.dst q.src q.width q.overlap) :
    observed v (callbacks c) q = operational LocalCHex.body (site q) c q.dst q.src q.width := by
  have chosen : LocalCMoveCall.visible v q = true := LocalCMoveCall.visible_iff.mpr ⟨valid.source, valid.target⟩
  rw [observed, if_pos chosen]
  simp only [site, callbacks]
  cases q.overlap <;> rfl

theorem safe (p : Policy) (clock : ValidClock c)
    (valid : Valid v m q.dst q.src q.width q.overlap) : Safe p (callbacks c) q := by
  have tag : (if q.overlap then 4 else 0) < 2^32 := by split <;> decide
  exact ⟨fun _ _ => LocalCTransferLog.beginReady LocalCHex.safe clock tag
           valid.src valid.srcEnd valid.width,
         fun _ _ => LocalCTransferLog.endReady (v := v) LocalCHex.inserted LocalCHex.safe
           (saved := LocalCTransferLog.save c q.width true) rfl rfl valid.dst valid.dstEnd valid.width⟩

theorem shift {x : ShiftSlots} {header base : Nat} {len cap pos : UInt64} (p : Policy) (o : Order)
    (clock : ValidClock c) (mem : Agree v m t) (io : matchesFiles f g)
    (ptr : word v m x.v0 8 = some header) (data : word v m header 8 = some base)
    (length : word v m (header+8) 8 = some len.toNat) (index : word v m x.index 8 = some pos.toNat)
    (a : LocalCMoveSites.Allocation v m base (cap.toNat*48))
    (items : Readable m base (len.toNat*48)) (hit : pos < len)
    (room : len ≤ cap) (limit : cap ≤ 8) :
    PreservedAt p v m t f g c .shift (LocalCMoveArgs.shift o x)
      (LocalCMoveArgs.shiftArgs base len pos) (LocalCMoveArgs.shiftLoads o x header) := by
  have valid := LocalCMoveSites.shift a items hit room limit
  exact ⟨rfl, wrapper (q := LocalCMoveArgs.shiftArgs base len pos) c valid,
    LocalCMoveCall.shift o mem io ptr data length index a items hit room limit
      (privateCalls v c) (safe p clock valid)⟩

theorem growth {x : GrowthSlots} {d s : Nat} {oldSize newSize : UInt64} (p : Policy) (o : Order)
    (clock : ValidClock c) (mem : Agree v m t) (io : matchesFiles f g)
    (dest : word v m x.q 8 = some d) (src : word v m x.p 8 = some s)
    (old : word v m x.old 8 = some oldSize.toNat) (fresh : word v m x.fresh 8 = some newSize.toNat)
    {prior : Memory} (nonempty : 0 < oldSize.toNat)
    (a : LocalCMoveSites.Allocation v prior s oldSize.toNat)
    (items : Readable prior s oldSize.toNat)
    (grant : LocalCCalloc.Grant v prior d newSize.toNat) (limit : newSize ≤ 384)
    (priorBytes : ∀ i, i < oldSize.toNat → m (s+i) = prior (s+i))
    (newBytes : ∀ i, i < newSize.toNat → m (d+i) = LocalCCalloc.granted prior d newSize.toNat (d+i)) :
    PreservedAt p v m t f g c .growth (LocalCMoveArgs.growth o x)
      (LocalCMoveArgs.growthArgs d s oldSize newSize) (LocalCMoveArgs.growthLoads o x oldSize newSize) := by
  have valid := LocalCCalloc.growth nonempty a items grant limit
  exact ⟨rfl, wrapper (q := LocalCMoveArgs.growthArgs d s oldSize newSize) c valid,
    LocalCMoveCall.growth o mem io dest src old fresh nonempty a items grant limit
      priorBytes newBytes (privateCalls v c) (safe p clock valid)⟩

run_cmd do
  checkNativeProofAxioms ``privateCalls
  checkNativeProofAxioms ``wrapper
  checkNativeProofAxioms ``safe
  checkNativeProofAxioms ``shift
  checkNativeProofAxioms ``growth

end NativeProof.LocalCTransferCall
