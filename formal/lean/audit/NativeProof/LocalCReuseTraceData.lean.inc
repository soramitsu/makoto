import LocalCReuseOverlap
import LocalCRegrantTrace

/-!
Identify the input events following a successful registration. Each
octet is stored in original before memcpy reads it. The load of the
block's serial, the store through id, and the second load of the
pointer are separate. An empty argument performs just two stores.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Visible Memory Byte Cell window plan accesses)
open LocalCEvaluation (Policy Eval Files Event)
open LocalCRegrant (save getWord saveTail readTail saveLast accessOnly)
open LocalCInput (Start Write descriptor)
open LocalCHash (encode encodeSize)
open LocalCTest (word)

def byteEvents : Nat → List Byte → List Event
  | _, [] => []
  | a, x :: xs => save a [x] :: byteEvents (a+1) xs

def copiedEvent (b a : Nat) (xs : List Byte) :=
  Event.access (.move a (b+24) xs.length false) ⟨xs,xs.map Cell.byte,.address a⟩

def dataEvents (b id dst a serial : Nat) (xs : List Byte) : List Event :=
  if xs = [] then [save id (encode 0),save dst (descriptor 0 0)]
  else byteEvents (b+24) xs ++ [getWord b a,copiedEvent b a xs,getWord (b+16) serial,
    save id (encode serial),getWord b a,save dst (descriptor a xs.length)]

variable {v : Visible} {p : Policy} {m t u : Memory} {f g : Files} {es : List Event}
  {a b id dst serial : Nat} {xs : List Byte}

theorem fillTrace (run : Eval p (LocalCInput.fill v a xs) m f () t g es) :
    es = byteEvents a xs ∧ g = f ∧ Write m t a xs := by
  induction xs generalizing a m es with
  | nil =>
    rw [LocalCInput.fill] at run
    cases run
    exact ⟨rfl,rfl,⟨rfl,fun _ _ => rfl⟩⟩
  | cons x xs ih =>
    rw [LocalCInput.fill] at run
    obtain ⟨_,_,rfl,head,rest⟩ := saveTail run
    obtain ⟨rfl,rfl,tail⟩ := ih rest
    exact ⟨rfl,rfl,head.cons tail⟩

theorem copyTrace (ptr : word v m b 8 = some a)
    (image : window m ⟨b+24,xs.length⟩ = xs.map Cell.byte)
    (run : Eval p (LocalCInput.copy v b xs.length) m f () t g es) :
    es = [getWord b a,copiedEvent b a xs] ∧ g = f ∧ Write m t a xs := by
  obtain ⟨_,rfl,call⟩ := readTail ptr run
  obtain ⟨e,_,ok,rfl,ret⟩ := accessOnly call
  have got : e = plan (.move a (b+24) xs.length false) (xs.map Cell.byte) := by
    rw [← image]
    exact (accesses ok).2.1
  subst e
  cases ret
  refine ⟨?_,rfl,Write.created (act := .move a (b+24) xs.length false) rfl rfl⟩
  have bytes : LocalCFrame.value ∘ Cell.byte = _root_.id := rfl
  simp [plan,bytes,copiedEvent]

theorem dataTrace (env : Start v m b id dst a serial xs)
    (run : Eval p (LocalCInput.program v b id dst xs) m f () u g es) :
    es = dataEvents b id dst a serial xs ∧ g = f := by
  by_cases nil : xs = []
  · rw [LocalCInput.program,LocalCInput.stage,LocalCInput.save,if_pos nil,if_pos nil] at run
    obtain ⟨_,_,rfl,_,rest⟩ := saveTail (a := id) (bs := encode 0)
      (r := LocalCInput.put v dst (descriptor 0 0)) run
    obtain ⟨rfl,rfl⟩ := saveLast rest
    rw [dataEvents,if_pos nil]
    exact ⟨rfl,rfl⟩
  have raw := env.fresh nil
  have apart := raw.separate
  rw [LocalCInput.program,LocalCInput.stage,LocalCInput.save,if_neg nil,if_neg nil] at run
  obtain ⟨_,_,_,stage⟩ := firstPart run
  obtain ⟨_,rfl,rest⟩ := afterFirst stage run
  obtain ⟨_,_,_,loop⟩ := firstPart stage
  obtain ⟨_,rfl,call⟩ := afterFirst loop stage
  obtain ⟨rfl,rfl,original⟩ := fillTrace loop
  have ptr := ((original.same (b := b) (n := 8) (by omega)).wordAt v).trans raw.pointer
  obtain ⟨rfl,rfl,moved⟩ := copyTrace ptr original.image call
  have current := ((moved.same (b := b) (n := 8) (by omega)).wordAt v).trans ptr
  have identity := ((moved.same (b := b+16) (n := 8) (by omega)).wordAt v).trans
    (((original.same (by omega)).wordAt v).trans raw.identity)
  obtain ⟨_,rfl,out⟩ := readTail identity rest
  obtain ⟨_,_,rfl,stamp,read⟩ := saveTail out
  have keep := (stamp.same (b := b) (n := 8) (by
    rw [encodeSize];have sep := raw.idBlock;omega)).wordAt v
  obtain ⟨_,rfl,header⟩ := readTail (keep.trans current) read
  obtain ⟨rfl,rfl⟩ := saveLast header
  rw [dataEvents,if_neg nil,List.append_assoc]
  exact ⟨rfl,rfl⟩

run_cmd do
  checkNativeProofAxioms ``fillTrace
  checkNativeProofAxioms ``copyTrace
  checkNativeProofAxioms ``dataTrace

end NativeProof.LocalCReuse
