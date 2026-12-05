import CrcWideResult
import CrcReadSuffix
namespace Norito.Release.CrcReadWide
open CrcReadLaneTail (Count)
set_option maxRecDepth 16000

/-- Project only the actual X10/X11/X14 count transitions of a full read. -/
private inductive CountPath : Nat → Count → Count → Prop
  | done (t) : CountPath 973 t t
  | step (active : p≠973) (control : CrcReadSchedule.step p c=some (q,d))
      (later : CountPath q d t) : CountPath p c t

private theorem tailCounts {p c v bs t f rest x} (trace : CrcReadLaneTail.Joined p c v bs t f rest x) :
    CountPath p c t := by
  induction trace with
  | finish control _ => exact .step (by decide) control (.done _)
  | more control _ tag _ _ _ ih =>
    apply CountPath.step _ control ih
    rintro rfl; change none=some _ at tag; contradiction

private theorem countPath {p c v bs f rest} {trace : Trace p c v bs f rest} {t}
    (ending : EndsAt trace t) : CountPath p c t := by
  induction ending with
  | @tail _ _ _ _ _ _ path => exact tailCounts path
  | @more _ _ _ _ _ _ _ _ _ _ _ _ _ control _ tag _ _ _ _ ih =>
    apply CountPath.step _ control ih
    rintro rfl; change none=some _ at tag; contradiction

private theorem countUnique {p c t u} (a : CountPath p c t) (b : CountPath p c u) : t=u := by
  induction a with
  | done =>
    cases b with
    | done => rfl
    | step active _ _ => exact False.elim (active rfl)
  | step active edge _ ih =>
    cases b with
    | done => exact False.elim (active rfl)
    | step _ other later => rw [edge] at other; cases other; exact ih later

private theorem endValid {p c t n} (trace : CountPath p c t) (valid : CrcReadSchedule.inv p n c) :
    CrcReadSchedule.inv 973 n t := by
  induction trace with
  | done => exact valid
  | step active edge _ ih =>
    obtain ⟨_,_,_,_,_,_,same,_,_,_,_,_,_,next,_⟩ := CrcReadSchedule.laws valid active
    rw [edge] at same; cases same; exact ih next

theorem allEntryCounts {v bs f rest tmp} (trace : Trace 675 ⟨0,bs.length,tmp⟩ v bs f rest)
    (fit : bs.length<2^64) (t : Count) (endAt : EndsAt trace t) :
    t.ptr=bs.length-rest.length ∧ t.left=rest.length ∧ t.left<16 := by
  obtain ⟨u,atU,ptr,left⟩ := entryCount trace fit
  have path := countPath endAt
  have equal := countUnique path (countPath atU)
  have valid := endValid (n:=bs.length) path ⟨Nat.zero_add _,fit,trivial⟩
  exact ⟨equal ▸ ptr,equal ▸ left,valid.2.2.1⟩

#print axioms allEntryCounts
end Norito.Release.CrcReadWide

namespace Norito.Release.CrcReadObservations
open CrcReadWide
open CrcReadLaneTail (Count Regs)
open CrcLaneDecode (remW)
open Makoto.Crc64 Makoto.Crc64Fold
set_option maxRecDepth 12000

theorem anyRead {c v bs f rest} (trace : CrcReadWide.Trace 675 c v bs f rest) :
    CrcCopyResult.Read (remW (v.v 1)) bs 973 [remW (f.v 1)] rest ∧
    rest = bs.drop (bs.length-rest.length) ∧
    rest.foldl byteUpdate (remW (f.v 1)) = bs.foldl byteUpdate (remW (v.v 1)) := by
  have r : CrcCopyResult.Read (remW (v.v 1)) bs 973 [remW (f.v 1)] rest :=
    CrcReadWide.read .entry trace
  exact ⟨r,List.suffix_iff_eq_drop.mp (CrcReadWide.pendingSuffix r),
    by simpa only [CrcLanes.value,CrcLanes.single] using CrcCopyResult.readValue r⟩

theorem checksum {v f rest tmp xs n} (len : xs.length=n) (large : 16≤n) (fit : n<2^64)
    (seed : remW (v.v 1) = CrcCopyResult.seed (xs.take (CrcCopyResult.head n)) (n%16))
    (trace : CrcReadWide.Trace 675 ⟨0,(xs.drop (CrcCopyResult.head n)).length,tmp⟩ v
          (xs.drop (CrcCopyResult.head n)) f rest) :
    CrcCopyResult.tailReg rest (remW (f.v 1))=CrcCopyResult.checksum xs := by
  have fold := (anyRead trace).2.2
  have fitBytes : (xs.drop (CrcCopyResult.head n)).length<2^64 := by simp;omega
  obtain ⟨t,atEnd,_,_⟩ := entryCount trace fitBytes
  obtain ⟨_,remaining,lastCount⟩ := allEntryCounts trace fitBytes t atEnd
  have small : rest.length<16 := by omega
  have h : CrcCopyResult.head n ≤ 16 := by unfold CrcCopyResult.head CrcEdgeRegs.size;split <;> omega
  have pre : (xs.take (CrcCopyResult.head n)).length = CrcCopyResult.head n := by
    simp [len,Nat.min_eq_left (Nat.le_trans h large)]
  have first := CrcEdgeRegs.result .long ⟨n%16,by omega⟩ 0 (xs.take (CrcCopyResult.head n)) pre
  have last := CrcEdgeRegs.result .tail ⟨rest.length,small⟩ (remW (f.v 1)) rest (by rfl)
  rw [seed,CrcCopyResult.seed,first] at fold
  simp only [reduceCtorEq,↓reduceIte] at fold last
  rw [CrcCopyResult.tailReg,last,fold,← List.foldl_append,List.take_append_drop]
  rfl

#print axioms checksum
end Norito.Release.CrcReadObservations
namespace Norito.Release.CrcReadSuffix

theorem deterministic {m d p s reads out reads' out'}
    (first : Run m d p s reads out) (second : Run m d p s reads' out') :
    reads=reads' ∧ out=out' := by
  induction first generalizing reads' out' with
  | zero _ zero _ ih =>
    cases second with
    | zero _ _ next => exact ih next
    | init _ positive _ => exact False.elim (positive zero)
  | init _ positive _ ih =>
    cases second with
    | zero _ zero _ => exact False.elim (positive zero)
    | init _ _ next => exact ih next
  | loop _ more _ ih =>
    cases second with
    | loop _ _ next =>
      obtain ⟨same,result⟩ := ih next
      exact ⟨congrArg (_ :: ·) same,result⟩
    | last _ one _ => omega
  | last _ one _ ih =>
    cases second with
    | loop _ more _ => omega
    | last _ _ next =>
      obtain ⟨same,result⟩ := ih next
      exact ⟨congrArg (_ :: ·) same,result⟩
  | exit _ => cases second; exact ⟨rfl,rfl⟩

theorem anyFromBarrett {m d s reads out} (run : Run m d 973 s reads out) (tail : s.x11<16) :
    reads=addresses s.x10 s.x11 ∧ out=returned m (finished m s) d :=
  deterministic run (fromBarrett m d s tail).1

#print axioms anyFromBarrett
end Norito.Release.CrcReadSuffix
