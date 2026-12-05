import Utf8ScalarRows
import Utf8Pack
import audit.Norito.Utf8Machine
namespace Norito.Release.Utf8Vector
open Makoto.Utf8 Makoto.Utf8.Lookup Norito.Utf8Machine Norito.Release.Utf8Result
abbrev B := Fin 256

def flagsAt (p b : Nat) : Nat :=
  nativeHi[p/16]?.getD 0 &&& nativeLo[p%16]?.getD 0 &&& nativeCur[b/16]?.getD 0

theorem flagsLink (p b : Nat) : flagsAt p b = flags p b := rfl

def error (h : History) (b : B) : Nat :=
  flagsAt h.one b.val ^^^ (if 224 ≤ h.two ∨ 240 ≤ h.three then 128 else 0)

private theorem xorZero (a b : Nat) : a ^^^ b = 0 ↔ a=b := by
  constructor
  · intro h;apply Nat.eq_of_testBit_eq;intro i
    have eq := congrArg (fun n : Nat => n.testBit i) h
    simp only [Nat.testBit_xor,Nat.zero_testBit] at eq
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  · rintro rfl;simp

private theorem orZero (a b : Nat) : a ||| b = 0 ↔ a=0 ∧ b=0 := by
  constructor
  · intro h
    have both (i : Nat) : a.testBit i = false ∧ b.testBit i = false := by
      have eq := congrArg (fun n : Nat => n.testBit i) h
      simpa only [Nat.testBit_or,Nat.zero_testBit,Bool.or_eq_false_iff] using eq
    exact ⟨Nat.eq_of_testBit_eq (fun i => by simpa only [Nat.zero_testBit] using (both i).1),Nat.eq_of_testBit_eq (fun i => by simpa only [Nat.zero_testBit] using (both i).2)⟩
  · rintro ⟨rfl,rfl⟩;rfl

def bytesBounded (xs : List Nat) := ∀ x ∈ xs, x<256

private theorem errorBound (h : History) (b : B) : error h b < 256 := by
  have tab : nativeCur.all (· < 256) = true := by decide
  have v : nativeCur[b.val/16]?.getD 0 < 256 := by
    cases x : nativeCur[b.val/16]? with
    | none => simp
    | some a =>
      have mem := List.mem_of_getElem? x
      simpa using (List.all_eq_true.mp tab) a mem
  apply Nat.xor_lt_two_pow (n:=8) (Nat.and_lt_two_pow _ v)
  split <;> decide

theorem noError (h : History) (b : B) : error h b=0 ↔ acceptsPair h b := by
  unfold error;rw [xorZero,flagsLink];rfl

def update : List Nat → History → List B → List Nat
  | _, _, [] => []
  | acc,h,b::bs => (acc.headD 0 ||| error h b) :: update acc.tail (h.push b.val) bs

def clean (acc : List Nat) := acc.all (· == 0)

def maximum (xs : List Nat) := xs.foldr Nat.max 0

theorem maximumLt (xs : List Nat) (k : Nat) (positive : 0<k) :
    maximum xs<k ↔ ∀ b ∈ xs, b<k := by
  induction xs with
  | nil => simp [maximum,positive]
  | cons x xs ih =>
    change max x (maximum xs) < k ↔ _
    simp [Nat.max_lt,ih]

theorem maximumZero (xs : List Nat) : decide (maximum xs=0) = true ↔ clean xs=true := by
  have below := maximumLt xs 1 (by decide)
  simp only [clean,List.all_eq_true,beq_iff_eq,decide_eq_true_eq]
  simpa only [Nat.lt_one_iff] using below

private theorem orAscii (a b : Nat) : a ||| b < 128 ↔ a<128 ∧ b<128 := by
  constructor
  · intro h; exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h,Nat.lt_of_le_of_lt Nat.right_le_or h⟩
  · rintro ⟨ha,hb⟩; exact Nat.or_lt_two_pow (n:=7) ha hb

/-- The four 16-byte loads, three ORs, and horizontal unsigned maximum before the bit-7 test. -/
def max64 (read : Nat → Nat) := maximum ((List.range 16).map fun i =>
  (read (i+48) ||| read (i+32)) ||| (read (i+16) ||| read i))

theorem max64Clear (read : Nat → Nat) : max64 read<128 ↔ ∀ i<64, read i<128 := by
  unfold max64
  rw [maximumLt _ 128 (by decide)]
  simp only [List.forall_mem_map,List.mem_range,orAscii]
  constructor
  · intro all i hi
    by_cases a : i<16
    · exact (all i a).2.2
    by_cases b : i<32
    · simpa [Nat.sub_add_cancel (show 16≤i by omega)] using (all (i-16) (by omega)).2.1
    by_cases c : i<48
    · simpa [Nat.sub_add_cancel (show 32≤i by omega)] using (all (i-32) (by omega)).1.2
    · simpa [Nat.sub_add_cancel (show 48≤i by omega)] using (all (i-48) (by omega)).1.1
  · intro all i hi; exact ⟨⟨all _ (by omega),all _ (by omega)⟩,all _ (by omega),all _ (by omega)⟩

theorem updated (acc : List Nat) (h : History) (bs : List B) (len : acc.length=bs.length) :
    clean (update acc h bs) = true ↔ clean acc = true ∧ steps acceptsPair h bs := by
  induction bs generalizing h acc with
  | nil =>
    have e : acc=[] := by simpa using len
    simp [e,clean,steps,update]
  | cons b bs ih =>
    cases acc with
    | nil => simp at len
    | cons v vs =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      change ((v ||| error h b == 0) && clean (update vs (h.push b.val) bs)) = true ↔
          ((v == 0) && clean vs) = true ∧ acceptsPair h b ∧ steps acceptsPair (h.push b.val) bs
      simp [ih vs (h.push b.val) len,orZero,noError,and_assoc,and_left_comm,and_comm]

theorem updateBound (acc : List Nat) (h : History) (bs : List B) (old : bytesBounded acc) :
    bytesBounded (update acc h bs) := by
  induction bs generalizing h acc with
  | nil => simp [update,bytesBounded]
  | cons b bs ih =>
    cases acc with
    | nil =>
      simp only [update,List.headD_nil,List.tail_nil,Nat.zero_or]
      exact List.forall_mem_cons.mpr ⟨errorBound _ _,ih [] (h.push b.val) old⟩
    | cons x xs =>
      simp only [bytesBounded,List.forall_mem_cons] at old
      exact List.forall_mem_cons.mpr ⟨Nat.or_lt_two_pow (n:=8) old.1 (errorBound _ _),ih xs (h.push b.val) old.2⟩

theorem updateLen (acc : List Nat) (h : History) (bs : List B) : (update acc h bs).length = bs.length := by
  induction bs generalizing h acc with
  | nil => rfl
  | cons b bs ih => simp [update,ih]

def advanced (h : History) (bs : List B) := bs.foldl (fun s b => s.push b.val) h

/-- Complete vector rounds consume 16 input bytes. The final scratch vector always
    contains a sentinel, including at an exact multiple of the vector width. -/
inductive Run : History → List Nat → List B → Bool → Prop where
  | finish (h : History) (acc : List Nat) (tail : List B) (lt : tail.length<16) :
      Run h acc tail (decide (maximum (update acc h (tail ++ List.replicate (16-tail.length) 0)) % 256 = 0))
  | block (h : History) (acc : List Nat) (head tail : List B) (len : head.length=16)
      (rest : Run (advanced h head) (update acc h head) tail v) : Run h acc (head++tail) v

private theorem splitSent (h : History) (xs ys : List B) : withSentinel acceptsPair h (xs++ys) ↔
    steps acceptsPair h xs ∧ withSentinel acceptsPair (advanced h xs) ys := by
  induction xs generalizing h with
  | nil => simp [steps,advanced]
  | cons b bs ih => simp [withSentinel,steps,ih,advanced,and_assoc]

private theorem stable (h : History) (bound : h.one<256) (ok : acceptsPair h 0) : acceptsPair (h.push 0) 0 := by
  change flags h.one 0 = (if 224 ≤ h.two ∨ 240 ≤ h.three then 128 else 0) at ok
  rw [flags_eq _ _ bound (by decide)] at ok
  change flags 0 0 = (if 224 ≤ h.one ∨ 240 ≤ h.two then 128 else 0)
  rw [flags_eq _ _ (by decide) (by decide)]
  simp [specFlags,Makoto.Utf8.Lookup.cont] at *;split at ok <;> split at ok <;> omega

private theorem within (h : History) (bytes : List B) (bound : h.one<256) : (advanced h bytes).one<256 := by
  induction bytes generalizing h with
  | nil => exact bound
  | cons b bs ih => exact ih (h.push b.val) b.isLt

theorem returned {h acc bs v} (run : Run h acc bs v) (len : acc.length=16) (bound : h.one<256) (bytes : bytesBounded acc) :
    v = true ↔ clean acc = true ∧ withSentinel acceptsPair h bs := by
  induction run with
  | finish h acc tail lt =>
    rw [Nat.mod_eq_of_lt ((maximumLt _ 256 (by decide)).mpr (updateBound _ _ _ bytes)),maximumZero,updated _ _ _ (by simp;omega)]
    rw [show 16-tail.length = (15-tail.length)+1 by omega,padded_sentinel _ stable _ bound]
  | block h acc head tail lenH _ ih =>
    rw [ih (by rw [updateLen,lenH]) (within h head bound) (updateBound _ _ _ bytes),updated _ _ _ (by omega),splitSent,and_assoc]

theorem existsRun (h : History) (acc : List Nat) (bs : List B) : ∃ v, Run h acc bs v := by
  induction n : bs.length using Nat.strongRecOn generalizing h acc bs with
  | ind n ih =>
    by_cases short : bs.length<16
    · exact ⟨_,.finish h acc bs short⟩
    · obtain ⟨v,rest⟩ := ih (bs.drop 16).length (by simp;omega) (advanced h (bs.take 16))
          (update acc h (bs.take 16)) (bs.drop 16) rfl
      exact ⟨v,(List.take_append_drop 16 bs) ▸ Run.block h acc (bs.take 16) (bs.drop 16)
        (by simp;omega) rest⟩

theorem language (bs : List B) {v : Bool} (r : Run initial (List.replicate 16 0) bs v) :
    v=true ↔ scalar 0 128 192 (bs.map Fin.val) := by
  have a := returned r (by simp) (by decide) (by simp [bytesBounded])
  rw [← padded_sentinel acceptsPair stable _ (by decide) bs 0,padded_native] at a
  simpa [clean] using a
end Norito.Release.Utf8Vector
