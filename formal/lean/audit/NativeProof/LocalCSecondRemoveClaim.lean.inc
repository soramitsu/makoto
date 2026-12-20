import LocalCSecondRemoveReturn
import LocalCCleanupStep

/-!
The caller claims the only live block before reading the bytes in
memcmp. Both reads are by extent. A zero tag takes the no-pointer
branch and performs neither the claim nor the comparison.
-/
namespace NativeProof.LocalCSecond.Remove
open LocalCFrame (Visible Memory Byte window value)
open LocalCPrepare (Run Static Same putRun mapped zeroWord block)
open LocalCMove (Readable)
open LocalCEvaluation (Policy Inserts)
open LocalCImages (Code)
open LocalCLookupIO (seq)
open LocalCHash (load loadInserts perform performInserts wordLoad joinInserts)
open LocalCReuse (Object Active)
open LocalCTest (word)
open LocalCCleanup (firstSlot firstSlotInserts requireWord requireInserts required liveCheck)

def compare (v : Visible) (a n : Nat) :=
  perform v (.load a n) fun x =>
  perform v (.load 920 n) fun y => if x.reads = y.reads then (.done () : Code) else .stop

def unclaimed (v : Visible) :=
  load v 928 4 fun flag => if flag = 0 then (.done () : Code) else .stop

def claim (v : Visible) (a n id : Nat) :=
  seq (firstSlot v a) (seq (unclaimed v)
    (seq (requireWord v 912 (fun x => x == id))
      (seq (requireWord v 904 (fun x => x == n))
        (seq (LocalCInput.put v 928 [1,0,0,0]) (compare v a n)))))

structure Claimed (v : Visible) (m t : Memory) (key : List Byte) : Prop where
  stat : Static v t
  frame : ∀ j, j < 928 ∨ 932 ≤ j → t j = m j
  empty : key = [] → t = m
  held : key ≠ [] → word v t 928 4 = some 1 ∧ Readable t 896 36

variable {v : Visible} {m t : Memory} {base a n : Nat} {key : List Byte}

theorem claimInserts (v : Visible) (a n id : Nat) :
    Inserts v (claim v a n id) (claim v a n id) := by
  apply joinInserts (firstSlotInserts ..)
  apply joinInserts
  · apply loadInserts
    intro x
    split
    · exact .done
    · exact .stop
  apply joinInserts requireInserts
  apply joinInserts requireInserts
  apply joinInserts (LocalCInput.putInserts ..)
  apply performInserts
  intro x
  apply performInserts
  intro y
  split
  · exact .done
  · exact .stop

theorem checked (p : Policy) (s : Static v t) (bound : a+n ≤ 8208) (size : n ≤ 8)
    (left : Readable t a n) (right : Readable t 920 n)
    (same : (window t ⟨a,n⟩).map value = (window t ⟨920,n⟩).map value) :
    Run v p (compare v a n) t t := by
  obtain ⟨pub,one,stay,_⟩ := wordLoad (LocalCAggregate.publicWord (s.pub bound) left)
  obtain ⟨pub',two,stay',_⟩ := wordLoad (LocalCAggregate.publicWord (s.pub (by omega)) right)
  refine ⟨?_,[LocalCHash.readEvent t a n,LocalCHash.readEvent t 920 n],?_⟩
  · unfold compare
    apply performInserts
    intro x
    apply performInserts
    intro y
    split
    · exact .done
    · exact .stop
  intro f
  rw [compare,perform,if_pos pub]
  apply LocalCEvaluation.Eval.access one
  rw [stay,perform,if_pos pub']
  apply LocalCEvaluation.Eval.access two
  have eq : (LocalCHash.readEffect t a n).reads = (LocalCHash.readEffect t 920 n).reads := same
  rw [stay',if_pos eq]
  exact .done

theorem originalLive (active : Active v m 0 base a key) (size : key.length ≤ 8) :
    Readable m 920 8 ∧ LocalCTableInit.Zero m 928 4 := by
  have written : LocalCInput.Write m m 920 key := ⟨active.original,fun _ _ => rfl⟩
  have rest := active.rest
  change ∀ i, key.length ≤ i → i < 12 → m (920+i) = .byte 0 at rest
  constructor
  · intro i hi
    by_cases k : i < key.length
    · exact written.live i k
    · exact ⟨0,rest i (by omega) (by omega)⟩
  · intro i hi
    simpa only [← Nat.add_assoc] using rest (8+i) (by omega) (by omega)

theorem blockLive (active : Active v m 0 base a key) (size : key.length ≤ 8) :
    Readable m 896 32 := by
  have ptr : Readable m 896 8 := (LocalCBucketEnd.initializedWord active.registered.pointer).1
  have len : Readable m 904 8 := (LocalCBucketEnd.initializedWord active.registered.size).1
  have id : Readable m 912 8 := (LocalCBucketEnd.initializedWord active.registered.identity).1
  have bytes := (originalLive active size).1
  intro i hi
  by_cases h : i < 8
  · exact ptr i h
  by_cases h' : i < 16
  · rw [show 896+i = 904+(i-8) by omega]
    exact len _ (by omega)
  by_cases h'' : i < 24
  · rw [show 896+i = 912+(i-16) by omega]
    exact id _ (by omega)
  rw [show 896+i = 920+(i-24) by omega]
  exact bytes _ (by omega)

theorem claimed (p : Policy) (s : Static v m) (obj : Object v m 0 base a 6992 24 key)
    (nonempty : key ≠ []) (live : word v m 864 8 = some 1) :
    ∃ t, Run v p (claim v a key.length (base+1)) m t ∧ Claimed v m t key := by
  have active := obj.active nonempty
  have reg := active.registered
  have check : Run v p (liveCheck v) m m :=
    required (test := fun x => decide (0 < x)) p live (by decide)
  have find : Run v p (firstSlot v a) m m :=
    check.thenDo ((required (test := fun x => x == a) p reg.pointer (by simp)).thenDo check)
  obtain ⟨bytes,unused⟩ := originalLive active obj.limit
  have flag : Run v p (unclaimed v) m m := by
    apply Run.read (zeroWord (s.pub (by decide)) unused)
    · intro x
      split
      · exact .done
      · exact .stop
    exact Run.skip
  have id := required (test := fun x => x == base+1) p reg.identity (by simp)
  have len := required (test := fun x => x == key.length) p reg.size (by simp)
  obtain ⟨t,mark,w⟩ := putRun p s 928 [1,0,0,0] (by decide)
  have fixed (j : Nat) (ok : j < 928 ∨ 932 ≤ j) : t j = m j :=
    w.frame j (by simp [LocalCFrame.inside];omega)
  have stat := s.after (mapped w)
  have range := obj.place.range nonempty
  have size := obj.limit
  have left : Same m t a key.length := fun _ _ => fixed _ (by omega)
  have right : Same m t 920 key.length := fun _ _ => fixed _ (by omega)
  have old : Readable m 920 key.length := fun _ h => bytes _ (by omega)
  have test : Run v p (compare v a key.length) t t := by
    apply checked p stat range.2 size (left.live obj.bytes) (right.live old)
    have data := obj.value
    rw [LocalCDecision.data,obj.fields] at data
    have before : window m ⟨920,key.length⟩ = key.map LocalCFrame.Cell.byte := active.original
    rw [LocalCHash.Same.image left,LocalCHash.Same.image right,before,List.map_map]
    rw [show value ∘ LocalCFrame.Cell.byte = _root_.id from rfl,List.map_id]
    exact data
  refine ⟨t,find.thenDo (flag.thenDo (id.thenDo (len.thenDo (mark.thenDo test)))),
    stat,fixed,fun nil => (nonempty nil).elim,fun _ => ⟨?_,?_⟩⟩
  · have readable : Readable t 928 4 := w.live
    rw [LocalCAggregate.publicWord (stat.pub (by decide)) readable]
    unfold LocalCImages.scalar
    have bits := w.bytes
    change (window t ⟨928,4⟩).map value = [1,0,0,0] at bits
    rw [bits]
    rfl
  · intro j hj
    by_cases lo : j < 32
    · rw [fixed _ (by omega)]
      exact blockLive active size j lo
    rw [show 896+j = 928+(j-32) by omega]
    exact w.live _ (by simp;omega)

run_cmd do
  checkNativeProofAxioms ``claimInserts
  checkNativeProofAxioms ``checked
  checkNativeProofAxioms ``originalLive
  checkNativeProofAxioms ``blockLive
  checkNativeProofAxioms ``claimed

end NativeProof.LocalCSecond.Remove
