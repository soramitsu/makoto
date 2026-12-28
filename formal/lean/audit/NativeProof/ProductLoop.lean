import audit.NativeProof.Product

namespace NativeProof.ProductLoop
open CoreExec
open Comparison (Digits Scratch)
open Product (slowBegin fast loopTail stepIndex lowerChoice lowerCall afterLower upperChoice upperCall afterUpper)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def part (n : Nat) := n % Limbs.base
def pack (l h : Nat) := part l + Limbs.base * part h
private theorem part_lt (n : Nat) : part n < Limbs.base := Nat.mod_lt _ (by decide)
private theorem packed_low (l h : Nat) : pack l h % Limbs.base = part l := by
  simp [pack, Nat.mod_eq_of_lt (part_lt l)]
private theorem packed_high (l h : Nat) : pack l h / Limbs.base = part h := by
  rw [pack, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (part_lt l), Nat.zero_add]
private theorem packed_fits (l h : Nat) : pack l h < 2^64 := by
  have a := part_lt l
  have b := part_lt h
  unfold pack Limbs.base at *
  omega

structure Four where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Four.raw (d : Four) := [d.a,d.b,d.c,d.d]
def Four.parts (d : Four) := d.raw.map part
def Four.atD (d : Four) (k : Nat) := d.raw[k]?.getD 0
def writes (s : Scratch) (entries : List (Nat × Val)) : Scratch :=
  fun i => (entries.lookup i).getD (s i)

def frame (ds : List Nat) (d : Four) (lo hi k : Nat) (s : Scratch) : Frame :=
  #[.words ds, s 1, s 2, s 3, s 4, s 5, s 6, s 7, s 8, s 9, s 10, s 11, s 12, s 13,
  .words d.parts, .word (part lo), .word (part hi), .word k, s 18, s 19, s 20, s 21, s 22, s 23, s 24,
  s 25, s 26, s 27, s 28, s 29, s 30, s 31, s 32, s 33, s 34, s 35, s 36, s 37]

private def initial (ds : List Nat) (a b w : Nat) (flag : Bool) : Frame :=
  #[.words ds,.word a,.word b,.word w,.flag flag] ++ Array.replicate 33 .unset

def scratchInit (d : Four) (lo hi : Nat) := writes (fun _ => .unset)
  [(1,.word (pack d.a d.b)),(2,.word (pack d.c d.d)),(3,.word (pack lo hi)),(4,.flag false),
   (10,.word (part d.a)),(11,.word (part d.b)),(12,.word (part d.c)),(13,.word (part d.d))]

def nonzero (v : Nat) := Val.word v != Val.word 0

section
attribute [local cbv_opaque] part pack
@[local cbv_eval] private theorem mask (l h : Nat) :
    binary .mask (.word (pack l h)) (.word 0xffffffff) = some (.word (part l)) := by
  rw [low_word, packed_low]
@[local cbv_eval] private theorem shift (l h : Nat) :
    binary .shr (.word (pack l h)) (.word 32) = some (.word (part h)) := by
  rw [high_word _ (packed_fits _ _), packed_high]
@[local cbv_eval] private theorem mul (a b : Nat) :
    binary .mul (.word (part a)) (.word (part b)) = some (.word (part a * part b)) :=
  checked_product _ _ (part_lt _) (part_lt _)

private theorem first_guard (p : Nat → Option Fn) (id aid fuel : Nat)
    (identity : p id = some (Product.compiled aid)) (ds : List Nat) (a b w : Nat) :
    observe p (fuel+1) id [.words ds,.word a,.word b,.word w] (some 0) =
      Addition.result p fuel (initial ds a b w (Val.word w == Val.word 1))
        (.branch (.copy 4) (fast aid) [] :: Product.slow aid) := by
  simp only [observe, identity]
  cbv

private theorem parse (p : Nat → Option Fn) (aid fuel : Nat) (ds : List Nat) (d : Four) (lo hi : Nat) :
    Addition.result p (fuel+9) (initial ds (pack d.a d.b) (pack d.c d.d) (pack lo hi) false)
      (.branch (.copy 4) (fast aid) [] :: Product.slow aid) =
    Addition.result p fuel (frame ds d lo hi 0 (scratchInit d lo hi)) (loopTail aid) := by cbv

def condition (s : Scratch) (k a : Nat) (bit : Bool) := writes s
  [(18,.flag true),(19,.word k),(20,.word (part a)),(21,.flag bit)]

private theorem round_head (p : Nat → Option Fn) (aid fuel k : Nat) (small : k < 4)
    (ds : List Nat) (d : Four) (lo hi : Nat) (s : Scratch) :
    Addition.result p (fuel+6) (frame ds d lo hi k s) (loopTail aid) =
    Addition.result p fuel (frame ds d lo hi k (condition s k (d.atD k) (nonzero (part (d.atD k)))))
      (lowerChoice aid :: (stepIndex ++ loopTail aid)) := by
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases cases with h | h | h | h <;> subst k <;> cbv

private theorem completed (p : Nat → Option Fn) (aid fuel : Nat)
    (ds : List Nat) (d : Four) (lo hi : Nat) (s : Scratch) :
    Addition.result p (fuel+4) (frame ds d lo hi 4 s) (loopTail aid) =
    some (.flag true,some (.words ds)) := by cbv

private theorem increment (p : Nat → Option Fn) (aid fuel k : Nat) (small : k < 4)
    (ds : List Nat) (d : Four) (lo hi : Nat) (s : Scratch) :
    Addition.result p (fuel+3) (frame ds d lo hi k s) (stepIndex ++ loopTail aid) =
    Addition.result p fuel (frame ds d lo hi (k+1) (writes s [(36,.word k),(37,.word (k+1))])) (loopTail aid) := by
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases cases with h | h | h | h <;> subst k <;> cbv

private theorem skipLower (p : Nat → Option Fn) (aid fuel k a : Nat)
    (ds : List Nat) (d : Four) (lo hi : Nat) (s : Scratch) :
    Addition.result p (fuel+1) (frame ds d lo hi k (condition s k a false))
      (lowerChoice aid :: (stepIndex ++ loopTail aid)) =
    Addition.result p fuel (frame ds d lo hi k (condition s k a false)) (stepIndex ++ loopTail aid) := by cbv

def beforeLow (s : Scratch) (k a lo : Nat) := writes (condition s k a true)
  [(22,.word k),(23,.word (part a)),(24,.word (part a * part lo))]

private theorem beginLower (p : Nat → Option Fn) (aid fuel k : Nat) (small : k < 4)
    (ds : List Nat) (d : Four) (lo hi : Nat) (s : Scratch) :
    Addition.result p (fuel+4) (frame ds d lo hi k (condition s k (d.atD k) true))
      (lowerChoice aid :: (stepIndex ++ loopTail aid)) =
    Addition.result p fuel (frame ds d lo hi k (beforeLow s k (d.atD k) lo))
      (lowerCall aid :: (afterLower aid ++ (stepIndex ++ loopTail aid))) := by
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases cases with h | h | h | h <;> subst k <;> cbv

def afterLow (s : Scratch) (bit : Bool) := writes s
  [(25,.flag true),(26,.flag true),(27,.flag false),(28,.flag bit)]

private theorem lowerResult (p : Nat → Option Fn) (aid fuel k a : Nat)
    (ds out : List Nat) (d : Four) (lo hi : Nat) (s : Scratch) (ok : Bool)
    (child : observe p (fuel+4) aid [.words ds,.word k,.word (part a * part lo)] (some 0) =
      some (.flag ok,some (.words out))) :
    Addition.result p (fuel+5) (frame ds d lo hi k (beforeLow s k a lo))
      (lowerCall aid :: (afterLower aid ++ (stepIndex ++ loopTail aid))) =
    if ok then
      Addition.result p fuel (frame out d lo hi k (afterLow (beforeLow s k a lo) (nonzero (part hi))))
        (upperChoice aid :: (stepIndex ++ loopTail aid))
    else some (.flag false, some (.words out)) := by
  unfold Addition.result Product.lowerCall
  rw [Product.invokeAt p (fuel+4) aid 25 0 _ _ _ _ _ _ _ _ _ (by cbv) (by cbv) (by cbv) (by cbv) (by cbv) child]
  cases ok <;> cbv

private theorem skipUpper (p : Nat → Option Fn) (aid fuel k : Nat)
    (ds : List Nat) (d : Four) (lo hi : Nat) (s : Scratch) :
    Addition.result p (fuel+1) (frame ds d lo hi k (afterLow s false))
      (upperChoice aid :: (stepIndex ++ loopTail aid)) =
    Addition.result p fuel (frame ds d lo hi k (afterLow s false)) (stepIndex ++ loopTail aid) := by cbv

def beforeHigh (s : Scratch) (k a hi : Nat) := writes (afterLow s true)
  [(29,.word (k+1)),(30,.word k),(31,.word (part a)),(32,.word (part a * part hi))]

private theorem beginUpper (p : Nat → Option Fn) (aid fuel k : Nat) (small : k < 4)
    (ds : List Nat) (d : Four) (lo hi : Nat) (s : Scratch) :
    Addition.result p (fuel+5) (frame ds d lo hi k (afterLow s true))
      (upperChoice aid :: (stepIndex ++ loopTail aid)) =
    Addition.result p fuel (frame ds d lo hi k (beforeHigh s k (d.atD k) hi))
      (upperCall aid :: (afterUpper ++ (stepIndex ++ loopTail aid))) := by
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases cases with h | h | h | h <;> subst k <;> cbv

def afterHigh (s : Scratch) := writes s [(33,.flag true),(34,.flag true),(35,.flag false)]

private theorem upperResult (p : Nat → Option Fn) (aid fuel k a : Nat)
    (ds out : List Nat) (d : Four) (lo hi : Nat) (s : Scratch) (ok : Bool)
    (child : observe p (fuel+4) aid [.words ds,.word (k+1),.word (part a * part hi)] (some 0) =
      some (.flag ok,some (.words out))) :
    Addition.result p (fuel+5) (frame ds d lo hi k (beforeHigh s k a hi))
      (upperCall aid :: (afterUpper ++ (stepIndex ++ loopTail aid))) =
    if ok then
      Addition.result p (fuel+1) (frame out d lo hi k (afterHigh (beforeHigh s k a hi)))
        (stepIndex ++ loopTail aid)
    else some (.flag false, some (.words out)) := by
  unfold Addition.result Product.upperCall
  rw [Product.invokeAt p (fuel+4) aid 33 0 _ _ _ _ _ _ _ _ _ (by cbv) (by cbv) (by cbv) (by cbv) (by cbv) child]
  cases ok <;> cbv

end

def addPart (x : Digits) (k a w : Nat) := Addition.model (7-k) x k (part a * part w)

def simulate (d : Four) (lo hi : Nat) : Nat → Nat → Digits → Bool × Digits
  | 0, _, x => (true,x)
  | steps+1, k, x =>
    let a := d.atD k
    if nonzero (part a) then
      let l := addPart x k a lo
      if l.1 = 0 then
        if nonzero (part hi) then
          let h := addPart l.2 (k+1) a hi
          if h.1 = 0 then simulate d lo hi steps (k+1) h.2 else (false,h.2)
        else simulate d lo hi steps (k+1) l.2
      else (false,l.2)
    else simulate d lo hi steps (k+1) x

def observation (result : Bool × Digits) : Option (Val × Option Val) :=
  some (.flag result.1,some (.words (Addition.normalized result.2)))

private theorem add_run (p : Nat → Option Fn) (aid : Nat) (adder : p aid = some Addition.compiled)
    (fuel k a w : Nat) (x : Digits) (enough : 24*(7-k)+10 ≤ fuel) :
    observe p fuel aid [.words (Addition.normalized x), .word k, .word (part a*part w)] (some 0) =
      some (.flag ((addPart x k a w).1=0),some (.words (Addition.normalized (addPart x k a w).2))) := by
  have fits : part a * part w < 2^64 := by
    change part a * part w < Limbs.base*Limbs.base
    exact Nat.mul_lt_mul_of_lt_of_le (part_lt _) (Nat.le_of_lt (part_lt _)) (by decide)
  have h := Addition.all_digits p aid adder x k (part a * part w) (fuel-(24*(7-k)+10)) fits
  rw [show fuel-(24*(7-k)+10)+24*(7-k)+10=fuel by omega] at h
  exact h

private theorem loop_result (p : Nat → Option Fn) (aid : Nat) (adder : p aid = some Addition.compiled)
    (d : Four) (lo hi n k extra : Nat) (left : k+n=4) (x : Digits) (s : Scratch) :
    Addition.result p (extra+32*n+160) (frame (Addition.normalized x) d lo hi k s) (loopTail aid) =
    observation (simulate d lo hi n k x) := by
  induction n generalizing k x extra s with
  | zero =>
    have hk : k=4 := by omega
    subst k
    exact completed p aid (extra+156) _ d lo hi s
  | succ n ih =>
    have small : k<4 := by omega
    let baseFuel := extra+32*n+160
    have resume (c : Nat) (x' : Digits) (st : Scratch) :
        Addition.result p (baseFuel+c+3) (frame (Addition.normalized x') d lo hi k st) (stepIndex ++ loopTail aid) =
        observation (simulate d lo hi n (k+1) x') := by
      rw [increment _ _ _ _ small, show baseFuel+c=(extra+c)+32*n+160 by dsimp [baseFuel]; omega]
      exact ih _ _ (by omega) _ _
    rw [show extra+32*(n+1)+160 = (baseFuel+26)+6 by dsimp [baseFuel]; omega,
      round_head _ _ _ _ small]
    cases bit : nonzero (part (d.atD k)) with
    | false =>
      rw [skipLower p aid (baseFuel+25)]
      simpa only [simulate, bit, Bool.false_eq_true, ↓reduceIte] using resume 22 x _
    | true =>
      rw [beginLower p aid (baseFuel+22) k small]
      have low := add_run p aid adder (baseFuel+21) k (d.atD k) lo x (by dsimp [baseFuel]; omega)
      rw [lowerResult p aid (baseFuel+17) k (d.atD k) _ _ d lo hi s _ low]
      by_cases ok : (addPart x k (d.atD k) lo).1 = 0
      · simp only [ok, decide_true, ↓reduceIte, simulate, bit] 
        cases top : nonzero (part hi) with
        | false =>
          rw [skipUpper p aid (baseFuel+16)]
          exact resume 13 _ _
        | true =>
          rw [beginUpper p aid (baseFuel+12) k small]
          have high := add_run p aid adder (baseFuel+11) (k+1) (d.atD k) hi (addPart x k (d.atD k) lo).2
            (by dsimp [baseFuel]; omega)
          rw [upperResult p aid (baseFuel+7) k (d.atD k) _ _ d lo hi _ _ high]
          by_cases hok : (addPart (addPart x k (d.atD k) lo).2 (k+1) (d.atD k) hi).1 = 0
          · simp only [hok, decide_true, ↓reduceIte]
            exact resume 5 _ _
          · simp [hok, observation]
      · simp [ok, observation, simulate, bit]

theorem general_weight (p : Nat → Option Fn) (id aid : Nat) (fn : p id = some (Product.compiled aid))
    (adder : p aid = some Addition.compiled) (x : Digits) (d : Four) (lo hi extra : Nat)
    (general : pack lo hi ≠ 1) :
    observe p (extra+298) id [.words (Addition.normalized x), .word (pack d.a d.b), .word (pack d.c d.d),
      .word (pack lo hi)] (some 0) = observation (simulate d lo hi 4 0 x) := by
  rw [first_guard p id aid (extra+297) fn]
  have guard : (Val.word (pack lo hi) == Val.word 1) = false := by simp [general]
  rw [guard, parse p aid (extra+288)]
  exact loop_result _ _ adder _ _ _ 4 0 extra (by decide) _ _


private def terms (d : Four) (lo hi : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, k =>
    Limbs.base^k * (part (d.atD k) * part lo) +
      Limbs.base^(k+1) * (part (d.atD k) * part hi) + terms d lo hi n (k+1)

private theorem add_value (x : Digits) (k a w : Nat)
    (ok : (addPart x k a w).1 = 0) :
    Limbs.eval (Addition.normalized (addPart x k a w).2) =
      Limbs.eval (Addition.normalized x) + Limbs.base^k * (part a * part w) := by
  have h := Addition.conservation (7-k) x k (part a * part w) (Nat.le_refl _)
  change Limbs.eval (Addition.normalized (addPart x k a w).2) + _ * (addPart x k a w).1 = _ at h
  simpa only [ok, Nat.mul_zero, Nat.add_zero] using h

private theorem zero_of_clear {a : Nat} (h : nonzero a = false) : a = 0 := by
  simpa [nonzero, bne] using h

private theorem simulate_value (d : Four) (lo hi n k : Nat) (left : k+n=4) (x : Digits)
    (ok : (simulate d lo hi n k x).1 = true) :
    Limbs.eval (Addition.normalized (simulate d lo hi n k x).2) =
      Limbs.eval (Addition.normalized x) + terms d lo hi n k := by
  induction n generalizing k x with
  | zero => simp [simulate, terms]
  | succ n ih =>
    let a := d.atD k
    cases bit : nonzero (part (d.atD k)) with
    | false =>
      have z := zero_of_clear bit
      simp only [simulate, bit, Bool.false_eq_true, ↓reduceIte] at ok ⊢
      simpa [terms, z] using ih (k+1) (by omega) x ok
    | true =>
      simp only [simulate, bit, ↓reduceIte] at ok ⊢
      by_cases low : (addPart x k a lo).1=0
      · change (addPart x k (d.atD k) lo).1=0 at low
        simp only [low, ↓reduceIte] at ok ⊢
        have l := add_value _ _ _ _ low
        cases top : nonzero (part hi) with
        | false =>
          have z := zero_of_clear top
          simp only [top, Bool.false_eq_true, ↓reduceIte] at ok ⊢
          rw [ih _ (by omega) _ ok, l]
          simp [terms, z, Nat.add_assoc]
        | true =>
          simp only [top, ↓reduceIte] at ok ⊢
          by_cases high : (addPart (addPart x k (d.atD k) lo).2 (k+1) (d.atD k) hi).1=0
          · simp only [high, ↓reduceIte] at ok ⊢
            rw [ih _ (by omega) _ ok, add_value _ _ _ _ high, l]
            simp [terms, Nat.add_assoc]
          · simp [high] at ok
      · change (addPart x k (d.atD k) lo).1≠0 at low
        simp [low] at ok

private theorem total_product (d : Four) (lo hi : Nat) :
    terms d lo hi 4 0 = (pack d.a d.b + 2^64 * pack d.c d.d) * pack lo hi := by
  simp [terms, Four.atD, Four.raw, pack, Limbs.base]
  grind

private theorem unpack (v : Nat) (fit : v < 2^64) : pack v (v/Limbs.base) = v := by
  have high : v/Limbs.base < Limbs.base := by unfold Limbs.base; omega
  simpa [pack, part, Nat.mod_eq_of_lt high] using Nat.mod_add_div v Limbs.base

/-- Exact returned register and Boolean for every legal pair of magnitude
words and weight. The checked call uses 298 instructions of path budget
plus arbitrary surplus. -/
def expected (x : Digits) (lo hi w : Nat) : Bool × Digits :=
  if w=1 then
    let l := Addition.model 7 x 0 lo
    let h := Addition.model 5 l.2 2 hi
    ((l.1 == 0) && (h.1 == 0), h.2)
  else simulate ⟨lo,lo/Limbs.base,hi,hi/Limbs.base⟩ w (w/Limbs.base) 4 0 x

theorem all_words (p : Nat → Option Fn) (id aid : Nat) (fn : p id = some (Product.compiled aid))
    (adder : p aid = some Addition.compiled) (x : Digits) (lo hi w extra : Nat)
    (lowWord : lo < 2^64) (highWord : hi < 2^64) (weight : w < 2^64) :
    observe p (extra+298) id [.words (Addition.normalized x), .word lo, .word hi, .word w] (some 0) =
      observation (expected x lo hi w) := by
  by_cases one : w=1
  · subst w
    exact Product.unit_weight p id aid fn adder x lo hi (extra+98) lowWord highWord
  · let d : Four := ⟨lo,lo/Limbs.base,hi,hi/Limbs.base⟩
    have result := general_weight p id aid fn adder x d w (w/Limbs.base) extra (by rw [unpack _ weight]; exact one)
    simpa only [d, unpack lo lowWord, unpack hi highWord, unpack w weight, expected, if_neg one] using result

theorem arithmetic (p : Nat → Option Fn) (id aid : Nat) (fn : p id = some (Product.compiled aid))
    (adder : p aid = some Addition.compiled) (x : Digits) (lo hi w extra : Nat)
    (lowWord : lo < 2^64) (highWord : hi < 2^64) (weight : w < 2^64) (out : List Nat)
    (ok : observe p (extra+298) id [.words (Addition.normalized x), .word lo, .word hi, .word w] (some 0) =
      some (.flag true,some (.words out))) :
    Limbs.Normal out ∧ Limbs.eval out = Limbs.eval (Addition.normalized x) + (lo + 2^64 * hi) * w := by
  by_cases one : w=1
  · subst w
    simpa only [Nat.mul_one] using Product.unit_value p id aid fn adder x lo hi (extra+98) lowWord highWord out ok
  · let d : Four := ⟨lo,lo/Limbs.base,hi,hi/Limbs.base⟩
    let r := simulate d w (w/Limbs.base) 4 0 x
    have actual := all_words p id aid fn adder x lo hi w extra lowWord highWord weight
    rw [ok, expected, if_neg one] at actual
    change some (Val.flag true,some (Val.words out)) = some (.flag r.1,some (.words (Addition.normalized r.2))) at actual
    have pair := Option.some.inj actual
    have success : r.1 = true := (Val.flag.inj (congrArg Prod.fst pair)).symm
    have output : out = Addition.normalized r.2 := Val.words.inj (Option.some.inj (congrArg Prod.snd pair))
    rw [output]
    refine ⟨Addition.normal _, ?_⟩
    have value := simulate_value d w (w/Limbs.base) 4 0 (by decide) x success
    simpa only [total_product, d, unpack lo lowWord, unpack hi highWord, unpack w weight] using value

end NativeProof.ProductLoop
