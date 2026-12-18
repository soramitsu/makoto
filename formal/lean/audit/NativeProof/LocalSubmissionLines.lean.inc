import LocalSubmissionRead

/-!
Group original stdio submissions by destination without expanding the
bytes into a large proof term. The pending word includes its sentinel.
When appending a fragment, the first sentinel is replaced by the next
payload. Keep a separate scale for each pending file.
-/
namespace NativeProof.LocalSubmissionLines
open LocalSubmissionRead (route width ending payload)
open LocalWireBytes (pack)

structure Line where
  word : Nat
  scale : Nat
deriving DecidableEq

def start : Line := ⟨1, 1⟩
def encode (bs : List Nat) : Line := ⟨pack bs, 256^bs.length⟩
def extend (a : Line) (word size : Nat) : Line :=
  ⟨a.word + a.scale * (word - 1), a.scale * 256^size⟩

private theorem positive (bs : List Nat) : 0 < pack bs := by
  induction bs with
  | nil => decide
  | cons b bs ih => rw [pack]; omega

private theorem appendWord (xs ys : List Nat) :
    pack xs + 256^xs.length * (pack ys - 1) = pack (xs ++ ys) := by
  induction xs with
  | nil =>
    have p := positive ys
    simp only [List.length_nil, List.nil_append, Nat.pow_zero, Nat.one_mul, pack]
    omega
  | cons b xs ih =>
    rw [List.cons_append, List.length_cons, Nat.pow_succ', pack, pack,
      Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, ih]

theorem join (xs ys : List Nat) :
    extend (encode xs) (pack ys) ys.length = encode (xs ++ ys) := by
  simp only [extend, encode, appendWord, List.length_append, Nat.pow_add]

structure Slots where
  a : Line
  p : Line
  r : Line
  t : Line
  l : Line
deriving DecidableEq

def empty : Slots := ⟨start, start, start, start, start⟩
def get (s : Slots) (d : Nat) : Line :=
  match d with
  | 65 => s.a
  | 80 => s.p
  | 82 => s.r
  | 84 => s.t
  | _ => s.l

def put (s : Slots) (d : Nat) (v : Line) : Slots :=
  match d with
  | 65 => {s with a := v}
  | 80 => {s with p := v}
  | 82 => {s with r := v}
  | 84 => {s with t := v}
  | _ => {s with l := v}

def tag (n : Nat) := route n / 4 % 256
def add (s : Slots) (n : Nat) := extend (get s (tag n)) (payload n) (width n)

-- Only valid channel tags can occur. A close cannot leave a fragment.
def check : List Nat → Slots → List Nat → Bool
  | [], s, js => decide (s = empty) && js.isEmpty
  | n :: ns, s, js =>
    if tag n ∈ [65,80,82,84,76] then
      if route n % 4 = 2 then
        if ending n = 1 then
          match js with
          | [] => false
          | j :: rest => j == tag n + 256*(add s n).word && check ns (put s (tag n) start) rest
        else check ns (put s (tag n) (add s n)) js
      else decide (get s (tag n) = start) && check ns s js
    else false

def completions (ns : List Nat) :=
  ns.filterMap fun n => if route n % 4 = 2 ∧ ending n = 1 then some (tag n) else none

theorem order {ns js : List Nat} {s : Slots} (ok : check ns s js = true) :
    js.map (· % 256) = completions ns := by
  induction ns generalizing s js with
  | nil =>
    simp [check] at ok
    simp [ok.2, completions]
  | cons n ns ih =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · rename_i valid
      have small : tag n < 256 := Nat.mod_lt _ (by decide)
      split at ok
      · rename_i write
        split at ok
        · rename_i lf
          cases js with
          | nil => contradiction
          | cons j rest =>
            obtain ⟨exactLine, tail⟩ := Bool.and_eq_true_iff.mp ok
            have eq := eq_of_beq exactLine
            have low : j % 256 = tag n := by omega
            rw [List.map_cons, low, ih tail]
            simp [completions, write, lf]
        · rename_i notLF
          rw [ih ok]
          simp [completions, notLF]
      · rename_i other
        rw [ih (Bool.and_eq_true_iff.mp ok).2]
        simp [completions, other]
    · contradiction

theorem unique {ns js ks : List Nat} {s : Slots} (ok : check ns s js = true)
    (also : check ns s ks = true) : js = ks := by
  induction ns generalizing s js ks with
  | nil =>
    simp only [check, Bool.and_eq_true, List.isEmpty_iff] at ok also
    exact ok.2.trans also.2.symm
  | cons n ns ih =>
    rw [check.eq_def] at ok also
    dsimp only at ok also
    split at ok <;> rename_i h
    · rw [if_pos h] at also
      split at ok <;> rename_i write
      · rw [if_pos write] at also
        split at ok <;> rename_i lf
        · rw [if_pos lf] at also
          cases js <;> cases ks <;> try contradiction
          obtain ⟨a, left⟩ := Bool.and_eq_true_iff.mp ok
          obtain ⟨b, right⟩ := Bool.and_eq_true_iff.mp also
          rw [ih left right, eq_of_beq a, eq_of_beq b]
        · rw [if_neg lf] at also
          exact ih ok also
      · rw [if_neg write] at also
        exact ih (Bool.and_eq_true_iff.mp ok).2 (Bool.and_eq_true_iff.mp also).2
    · contradiction

run_cmd do
  checkNativeProofAxioms ``join
  checkNativeProofAxioms ``order
  checkNativeProofAxioms ``unique

end NativeProof.LocalSubmissionLines
