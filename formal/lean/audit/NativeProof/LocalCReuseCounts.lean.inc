import LocalCReuseTrace

/-!
The only occurrence of the entry memory in the registration events
is the read of inside. Recover its four zero bytes and eliminate even
this dependency. Two histories with the same serial yield the same
registration effects for fixed input and allocator answers.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Memory Visible Byte window plan)
open LocalCEvaluation (Event)
open LocalCPrepare (used count)
open LocalCHash (readEvent readEffect octets)
open LocalCTest (word)

variable {v : Visible} {m : Memory} {a b base ins : Nat} {key val : List Byte}

def expected (base ins a b : Nat) (key val : List Byte) :=
  pairEvents (fun _ => .byte 0) base ins a b key val

theorem independent (outside : word v m 880 4 = some 0) :
    pairEvents m base ins a b key val = expected base ins a b key val := by
  have inv := LocalCDispatch.reencode ((window m ⟨880,4⟩).map LocalCFrame.value)
  have len : ((window m ⟨880,4⟩).map LocalCFrame.value).length = 4 := by simp [window]
  have same := (LocalCBucketEnd.initializedWord outside).2
  unfold LocalCImages.scalar at same
  rw [len,same] at inv
  have flag : readEvent m 880 4 = readEvent (fun _ => .byte 0) 880 4 := by
    simp only [readEvent,readEffect,plan,← inv]
    rfl
  simp only [expected,pairEvents,inputEvents,valueEvents,flag]

theorem byteCount (addr : Nat) (xs : List Byte) : (byteEvents addr xs).length = xs.length := by
  induction xs generalizing addr with
  | nil => rfl
  | cons x xs ih => simp only [byteEvents,List.length_cons,ih]

theorem inputCount (m : Memory) (i s a id dst : Nat) (xs : List Byte) :
    (inputEvents m i s a id dst xs).length = 3 + 17 * used 0 xs + xs.length := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [inputEvents,allocationEvents,dataEvents,used,List.cons_ne_nil,if_false,
      List.length_cons,List.length_nil,List.length_append,LocalCRegrant.eventCount,byteCount]
    omega

theorem actionCount (m : Memory) (base ins a b : Nat) (key val : List Byte)
    (skip : ins = 0 → val = []) :
    (pairEvents m base ins a b key val).length =
      5 + (if ins = 0 then 0 else 3) + 17 * count key val + key.length + val.length := by
  have grants : count key val = used 0 key + used 0 val := by
    unfold count used
    split <;> split <;> omega
  unfold pairEvents valueEvents
  by_cases off : ins = 0
  · rw [grants]
    simp only [if_pos off,List.length_append,List.length_cons,List.length_nil,inputCount,
      skip off,show used 0 [] = 0 by rfl]
    omega
  · simp only [if_neg off,List.length_append,List.length_cons,inputCount,grants]
    omega

run_cmd do
  checkNativeProofAxioms ``independent
  checkNativeProofAxioms ``byteCount
  checkNativeProofAxioms ``inputCount
  checkNativeProofAxioms ``actionCount

end NativeProof.LocalCReuse
