import LocalCPrepareRead

/-!
The two complete vector representations are loaded by value at the call
site. Recover every byte of a 24-byte argument from its three fields.
The generated function uses the copied key, including when its payload
has length zero and the pointer is null.
-/
namespace NativeProof.LocalCDispatch
open LocalCFrame (Memory Visible Byte window value)
open LocalCPrepare (Static Object Run address)
open LocalCInput (descriptor)
open LocalCRecord (field decode)
open LocalCMove (Public Readable)
open LocalCHash (octets encode readEffect perform wordLoad performInserts)
open LocalCEvaluation (Policy Inserts)
open LocalCTest (little word)
open LocalCImages (Code)

variable {m t : Memory} {v : Visible} {p : Policy} {a i : Nat}
  {bs : List Byte} {k : List Byte → Code}

theorem reencode (xs : List Byte) : octets xs.length (little xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change octets (xs.length+1) (x.val + 256 * little xs) = x :: xs
    rw [octets,show (x.val + 256 * little xs) / 256 = little xs by omega,ih]
    congr 1
    apply Fin.ext
    rw [Fin.val_ofNat]
    omega

theorem recover (xs : List Byte) (size : xs.length = 24) :
    encode (field xs 0) ++ encode (field xs 8) ++ encode (field xs 16) = xs := by
  have part (a : Nat) (limit : a + 8 ≤ 24) :
      encode (field xs a) = ((xs.drop a).take 8) := by
    have bound : ((xs.drop a).take 8).length = 8 := by
      simp only [List.length_take,List.length_drop]
      omega
    have ok := reencode ((xs.drop a).take 8)
    rw [bound] at ok
    exact ok
  rw [part 0 (by decide),part 8 (by decide),part 16 (by decide),List.drop_zero,
    List.append_assoc]
  have last : (xs.drop 16).take 8 = (xs.drop 8).drop 8 := by
    rw [List.drop_drop,List.take_of_length_le (by simp [size])]
  rw [last,List.take_append_drop,List.take_append_drop]

def image (m : Memory) (a : Nat) := (window m ⟨a,24⟩).map value

theorem copied (obj : Object v m i a bs) :
    image m a = descriptor (address i bs) bs.length := by
  have eq : decode (image m a) = ⟨address i bs,bs.length,bs.length⟩ :=
    (LocalCRecord.fields m a).trans obj.fields
  have re : encode (decode (image m a)).ptr ++ encode (decode (image m a)).len ++
      encode (decode (image m a)).cap = image m a :=
    recover _ (by simp [image,window])
  rw [eq] at re
  exact re.symm

def take (v : Visible) (a : Nat) (k : List Byte → Code) :=
  perform v (.load a 24) fun e => k e.reads

theorem takeInserts (added : ∀ ys, Inserts v (k ys) (k ys)) :
    Inserts v (take v a k) (take v a k) :=
  performInserts fun _ => added _

theorem takeRun (pub : Public v a 24) (live : Readable m a 24)
    (added : ∀ ys, Inserts v (k ys) (k ys)) (next : Run v p (k (image m a)) m t) :
    Run v p (take v a k) m t := by
  obtain ⟨es,ran⟩ := next.exec
  obtain ⟨ok,step,same,_⟩ := wordLoad (LocalCAggregate.publicWord pub live)
  refine ⟨takeInserts added,.access (.load a 24) (readEffect m a 24) :: es,?_⟩
  intro f
  rw [take,perform,if_pos ok]
  apply LocalCEvaluation.Eval.access step
  rw [same]
  exact ran f

theorem payload (s : Static v m) (obj : Object v m 0 24 bs) :
    ∀ j (h : j < bs.length), word v m (address 0 bs + j) 1 = some bs[j].val := by
  intro j h
  have bound : address 0 bs + j + 1 ≤ 8208 := by
    have limit := obj.limit
    unfold address LocalCPrepare.heap
    split <;> omega
  have live : Readable m (address 0 bs+j) 1 := by
    intro i hi
    rw [Nat.add_assoc]
    exact obj.bytes _ (by omega)
  rw [LocalCAggregate.publicWord (s.pub bound) live]
  have same := obj.value
  rw [LocalCDecision.data,obj.fields] at same
  have item := congrArg (fun ys : List Byte => ys[j]?) same
  simp [window,h] at item
  change some ((value (m (address 0 bs+j))).val + 256*0) = _
  rw [item,Nat.mul_zero,Nat.add_zero]

run_cmd do
  checkNativeProofAxioms ``reencode
  checkNativeProofAxioms ``recover
  checkNativeProofAxioms ``copied
  checkNativeProofAxioms ``takeInserts
  checkNativeProofAxioms ``takeRun
  checkNativeProofAxioms ``payload

end NativeProof.LocalCDispatch
