import LocalCRegrant
import LocalCReuseFill
import LocalCReuseCopy

/-!
The allocation is conditional on n. Its address is selected by the
allocator, while the position in blocks is selected by live++. The
two counters and event clock are read from the incoming state.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Visible Memory Byte inside)
open LocalCEvaluation (Policy)
open LocalCPrepare (Run Static block used Target fresh)
open LocalCRegrant (Allocated Counts Far freshRun)
open LocalCTest (word)
open LocalCLookupIO (seq)
open LocalCImages (Code)

def before (v : Visible) (a : Nat) (xs : List Byte) : Code :=
  if xs = [] then .done () else fresh v a xs.length

def input (v : Visible) (i a id dst : Nat) (xs : List Byte) : Code :=
  LocalCHash.load v 880 4 fun flag =>
    if flag = 0 ∧ xs.length ≤ 8 then
      seq (before v a xs) (LocalCInput.program v (block i) id dst xs)
    else .stop

structure Prepared (v : Visible) (m t : Memory) (i s a : Nat) (xs : List Byte) : Prop where
  counts : Counts v t (used i xs) (used s xs)
  active : xs ≠ [] → Allocated v m t i s a xs.length
  frame : ∀ j, (xs ≠ [] → Far i a xs.length j) → t j = m j

variable {v : Visible} {m t u : Memory} {i s a id dst : Nat} {xs : List Byte}

theorem prepare (p : Policy) (counts : Counts v m i s) (idx : i < 2) (limit : s < 4)
    (place : Place a xs) (room : Room m a xs) (size : xs.length ≤ 8) :
    ∃ t, Run v p (before v a xs) m t ∧ Prepared v m t i s a xs := by
  unfold before
  by_cases nil : xs = []
  · rw [if_pos nil]
    exact ⟨m,Run.skip,⟨by simpa only [used,if_pos nil] using counts,
      fun ne => (ne nil).elim,fun _ _ => rfl⟩⟩
  obtain ⟨lo,hi⟩ := place.range nil
  obtain ⟨t,ran,h⟩ := freshRun p counts idx limit (List.length_pos_iff.mpr nil) size lo hi room
  rw [if_neg nil]
  exact ⟨t,ran,⟨by simpa only [used,if_neg nil] using h.counts,
    fun _ => h,fun j hj => h.frame j (hj nil)⟩⟩

theorem start (h : Prepared v m t i s a xs) (idx : i < 2) (limit : s < 4)
    (place : Place a xs) (size : xs.length ≤ 8) (target : Target id dst) :
    LocalCInput.Start v t (block i) id dst a (s+1) xs := by
  have stat := h.counts.stat
  obtain ⟨⟨lo,hi⟩,loc⟩ := target
  refine ⟨size,stat.pub (by omega),stat.space (by omega),stat.pub (by omega),
    stat.space (by omega),by omega,place.null,?_⟩
  intro ne
  have raw := h.active ne
  obtain ⟨bottom,top⟩ := place.range ne
  have range : 896 ≤ block i ∧ block i+40 ≤ 4096 := by unfold block;omega
  exact ⟨raw.registered.pointer,raw.registered.identity,stat.pub (by omega),stat.space (by omega),
    stat.pub top,raw.grant,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega⟩

theorem inputRun (p : Policy) (counts : Counts v m i s) (idx : i < 2) (limit : s < 4)
    (outside : word v m 880 4 = some 0) (place : Place a xs) (room : Room m a xs)
    (size : xs.length ≤ 8) (target : Target id dst) :
    ∃ u, Run v p (input v i a id dst xs) m u ∧ Returned v m u i s a id dst xs := by
  obtain ⟨t,first,h⟩ := prepare p counts idx limit place room size
  obtain ⟨u,last,w,original⟩ := fillImage p (start h idx limit place size target)
  refine ⟨u,?_,countsAfter h.counts place target w,⟨place,size,w.live,w.fields,w.bytes,w.data,
    w.identity,fun ne => filled (h.active ne) idx (place.range ne).1 size target w original⟩,?_⟩
  · unfold input
    apply Run.read outside
    · intro x
      split
      · exact LocalCHash.joinInserts first.added last.added
      · exact .stop
    rw [if_pos ⟨rfl,size⟩]
    exact first.thenDo last
  · rintro j ⟨far,ids,desc⟩
    rw [w.frame j _ _ ids desc,h.frame j far]
    · by_cases nil : xs = []
      · simp [nil,inside]
      · have away := (far nil).1.2.2.1
        simp only [inside];omega
    · by_cases nil : xs = []
      · simp [nil,inside]
      · have away := (far nil).2
        simp only [inside];omega

run_cmd do
  checkNativeProofAxioms ``prepare
  checkNativeProofAxioms ``start
  checkNativeProofAxioms ``inputRun

end NativeProof.LocalCReuse
