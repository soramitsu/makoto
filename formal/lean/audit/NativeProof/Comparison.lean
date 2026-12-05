import audit.NativeProof.CoreExec

/-! The compiled comparator template is matched to the lifted kernel during
the source audit. Execute one basic block at a time so the branch on two
arbitrary input digits never needs a finite enumeration of their values. -/
namespace NativeProof.Comparison
open CoreExec
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

def different : List Stmt :=
  [.bounds 11 (.copy 2) ⟨0,none⟩, .letv 12 (.load ⟨0,some 11⟩),
   .bounds 13 (.copy 2) ⟨1,none⟩, .letv 14 (.load ⟨1,some 13⟩),
   .letv 15 (.binary .gt (.copy 12) (.copy 14)), .ret (.copy 15)]

def choice : Stmt := .branch (.copy 10) different []

def loop : Stmt := .loop [.letv 3 (.binary .gt (.copy 2) (.const (.word 0)))] (.copy 3)
  [.letv 4 (.load ⟨2,none⟩), .letv 5 (.binary .sub (.copy 4) (.const (.word 1))),
   .assign ⟨2,none⟩ (.copy 5), .bounds 6 (.copy 2) ⟨0,none⟩,
   .letv 7 (.load ⟨0,some 6⟩), .bounds 8 (.copy 2) ⟨1,none⟩,
   .letv 9 (.load ⟨1,some 8⟩), .letv 10 (.binary .ne (.copy 7) (.copy 9)), choice]

def tailCode : List Stmt := [loop, .ret (.const (.flag false))]
def compiled : Fn := ⟨16, .letv 2 (.use (.const (.word 7))) :: tailCode⟩

structure Digits where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat

def Digits.words (l : Digits) := [l.a, l.b, l.c, l.d, l.e, l.f, l.g]
def Digits.atD (l : Digits) (k : Nat) := l.words[k]?.getD 0

abbrev Scratch := Nat → Val
def frame (x y : Digits) (i : Nat) (s : Scratch) : Frame :=
  #[.words x.words, .words y.words, .word i, s 3, s 4, s 5, s 6, s 7, s 8, s 9, s 10,
    s 11, s 12, s 13, s 14, s 15]

def nextScratch (k a b : Nat) (unequal : Bool) (s : Scratch) : Scratch
  | 3 => .flag true
  | 4 => .word (k+1)
  | 5 | 6 | 8 => .word k
  | 7 => .word a
  | 9 => .word b
  | 10 => .flag unequal
  | j => s j

def result (p : Nat → Option Fn) (n : Nat) (f : Frame) (body : List Stmt) : Option (Val × Option Val) := do
  let (v, _) ← run p n f body
  return (v, none)

def unequal (a b : Nat) := Val.word a != Val.word b

private theorem headStep (p : Nat → Option Fn) (fuel k : Nat) (small : k < 7) (x y : Digits) (s : Scratch) :
    result p (fuel+11) (frame x y (k+1) s) tailCode =
    result p fuel (frame x y k (nextScratch k (x.atD k) (y.atD k) (unequal (x.atD k) (y.atD k)) s))
      (choice :: tailCode) := by
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases cases with h | h | h | h | h | h | h <;> subst k <;> cbv

private theorem choose (p : Nat → Option Fn) (fuel k a b : Nat) (x y : Digits) (s : Scratch) (bit : Bool) :
    result p (fuel+1) (frame x y k (nextScratch k a b bit s)) (choice :: tailCode) =
    result p fuel (frame x y k (nextScratch k a b bit s)) ((if bit then different else []) ++ tailCode) := by
  cases bit <;> cbv

private theorem endZero (p : Nat → Option Fn) (fuel : Nat) (x y : Digits) (s : Scratch) :
    result p (fuel+4) (frame x y 0 s) tailCode = some (.flag false, none) := by cbv

private def digitGT (a b : Nat) := decide (a > b)

section
attribute [local cbv_opaque] digitGT

@[local cbv_eval] private theorem wordGT (a b : Nat) :
    binary .gt (.word a) (.word b) = some (.flag (digitGT a b)) := rfl

private theorem finish (p : Nat → Option Fn) (fuel k : Nat) (small : k < 7) (x y : Digits) (s : Scratch) :
    result p (fuel+6) (frame x y k s) (different ++ tailCode) = some (.flag (digitGT (x.atD k) (y.atD k)), none) := by
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases cases with h | h | h | h | h | h | h <;> subst k <;> cbv

end

def compareAt (x y : Digits) : Nat → Bool
  | 0 => false
  | k+1 => if x.atD k = y.atD k then compareAt x y k else decide (x.atD k > y.atD k)

private theorem loop_result (p : Nat → Option Fn) (x y : Digits) (i : Nat) (ok : i ≤ 7) (extra : Nat) (s : Scratch) :
    result p (extra+12*i+8) (frame x y i s) tailCode = some (.flag (compareAt x y i), none) := by
  induction i generalizing s with
  | zero => simpa using endZero p (extra+4) x y s
  | succ k ih =>
    have small : k < 7 := by omega
    rw [show extra+12*(k+1)+8 = (extra+12*k+8+1)+11 by omega, headStep _ _ _ small, choose]
    by_cases equal : x.atD k = y.atD k
    · have h : unequal (x.atD k) (y.atD k) = false := by simp [unequal, equal]
      rw [h, compareAt, if_pos equal]
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact ih (by omega) _
    · have h : unequal (x.atD k) (y.atD k) = true := by simp [unequal, bne, equal]
      rw [h, compareAt, if_neg equal]
      simp only [↓reduceIte]
      exact finish p (extra+12*k+2) k small x y _

private theorem start (p : Nat → Option Fn) (id fuel : Nat) (hfn : p id = some compiled)
    (x y : Digits) :
    observe p (fuel+1) id [.words x.words, .words y.words] none =
      result p fuel (frame x y 7 (fun _ => .unset)) tailCode := by
  simp only [observe, hfn]
  cbv

/-- For every pair of seven-digit inputs, the actual matched Core helper
returns the reference most-significant-first comparison. -/
theorem all_digits (p : Nat → Option Fn) (id : Nat) (hfn : p id = some compiled)
    (x y : Digits) (extra : Nat) :
    observe p (extra+93) id [.words x.words, .words y.words] none =
      some (.flag (Limbs.greater x.words.reverse y.words.reverse), none) := by
  rw [start p id (extra+92) hfn, loop_result p x y 7 (by decide) extra]
  rfl

theorem word_order (p : Nat → Option Fn) (id : Nat) (hfn : p id = some compiled)
    (x y : Digits) (extra : Nat) (nx : Limbs.Normal x.words) (ny : Limbs.Normal y.words) :
    observe p (extra+93) id [.words x.words, .words y.words] none =
      some (.flag (Limbs.eval y.words < Limbs.eval x.words), none) := by
  have hx : Limbs.Normal x.words.reverse := by simpa [Limbs.Normal] using nx
  have hy : Limbs.Normal y.words.reverse := by simpa [Limbs.Normal] using ny
  rw [all_digits _ _ hfn, Limbs.greater_exact _ _ (by simp [Digits.words]) hx hy,
    Limbs.high_reverse, Limbs.high_reverse]

end NativeProof.Comparison
