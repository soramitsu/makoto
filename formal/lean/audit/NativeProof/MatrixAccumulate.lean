import audit.NativeProof.MatrixClassify

namespace NativeProof.MatrixAccumulate
open CoreExec
open Comparison (Scratch Digits)
open MatrixWire (Input)
open ProductLoop (writes)
open MatrixClassify (frame)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private def bindFlag (s : Scratch) (slot : Nat) (bit : Bool) := writes s [(slot,.flag bit)]

theorem dispatch (p : Nat → Option Fn) (pid fuel : Nat) (m : Input) (r c : Nat) (pos neg : List Nat)
    (a b : Nat) (wide : Bool) (w sg l h : Nat) (s : Scratch) (tail : List Stmt) (short : Bool) :
    Matrix.result p (fuel+1) (frame m r c pos neg a b wide w sg l h (MatrixClassify.setShort s short)) (Matrix.addRow pid ++ tail) =
    Matrix.result p fuel (frame m r c pos neg a b wide w sg l h (MatrixClassify.setShort s short))
      ((if short then Matrix.shortRow else Matrix.wideRow pid) ++ tail) := by cases short <;> cbv

/-- The short path performs checked multiplication and addition on exactly one
sign bucket. The explicit bounds here are the conditions for those two Core
word operations to succeed. -/
structure Small where
  initial : Nat
  low : Nat
  weight : Nat
  productFits : low*weight < 2^64
  sumFits : initial+low*weight < 2^64
  nonzero : weight ≠ 0

def initial (u : Small) := u.initial
def low (u : Small) := u.low
def weight (u : Small) := u.weight
def product (u : Small) := low u * weight u
def updated (u : Small) := initial u + product u

def limit (u : Small) := 18446744073709551615 / weight u
def capacity (u : Small) := 18446744073709551615 - product u

section
attribute [local cbv_opaque] initial low weight product updated limit capacity
@[local cbv_eval] private theorem quotient (u : Small) :
    binary .div (.word 18446744073709551615) (.word (weight u)) = some (.word (limit u)) := by
  change ((do guard (weight u ≠ 0); guard (limit u < 2^64); return Val.word (limit u)) : Option Val) = _
  have hi : limit u ≤ 18446744073709551615 := Nat.div_le_self _ _
  simp [guard, show weight u ≠ 0 from u.nonzero, show limit u < 2^64 by omega]
@[local cbv_eval] private theorem lowEnough (u : Small) :
    binary .gt (.word (low u)) (.word (limit u)) = some (.flag false) := by
  have pos : 0 < weight u := Nat.pos_of_ne_zero u.nonzero
  have fit : low u * weight u < 2^64 := u.productFits
  have h : low u ≤ limit u := (Nat.le_div_iff_mul_le pos).2 (by omega)
  change some (Val.flag (decide (limit u < low u))) = _
  simp [Nat.not_lt_of_ge h]
@[local cbv_eval] private theorem remaining (u : Small) :
    binary .sub (.word 18446744073709551615) (.word (product u)) = some (.word (capacity u)) := by
  change ((do guard (product u ≤ 18446744073709551615); guard (capacity u < 2^64); return Val.word (capacity u)) : Option Val) = _
  have fit : product u < 2^64 := u.productFits
  have hi : capacity u ≤ 18446744073709551615 := Nat.sub_le _ _
  simp [guard, show product u ≤ 18446744073709551615 by omega,show capacity u < 2^64 by omega]
@[local cbv_eval] private theorem room (u : Small) :
    binary .gt (.word (initial u)) (.word (capacity u)) = some (.flag false) := by
  have fit : initial u + product u < 2^64 := u.sumFits
  have h : initial u ≤ capacity u := by unfold capacity; omega
  change some (Val.flag (decide (capacity u < initial u))) = _
  simp [Nat.not_lt_of_ge h]
@[local cbv_eval] private theorem multiplySmall (u : Small) :
    binary .mul (.word (low u)) (.word (weight u)) = some (.word (product u)) := by
  change ((do guard (low u * weight u < 2^64); return Val.word (product u)) : Option Val) = _
  simp [guard,show low u * weight u < 2^64 from u.productFits]
@[local cbv_eval] private theorem addSmall (u : Small) :
    binary .add (.word (initial u)) (.word (product u)) = some (.word (updated u)) :=
  checked_add _ _ u.sumFits

theorem short_negative (p : Nat → Option Fn) (u : Small) (fuel : Nat) (m : Input) (r c : Nat)
    (pos neg : List Nat) (a : Nat) (wide : Bool) (h : Nat) (s : Scratch) (tail : List Stmt) :
    Matrix.result p (fuel+12) (frame m r c pos neg a (initial u) wide (weight u) 1 (low u) h s)
      (Matrix.shortRow ++ tail) =
    Matrix.result p fuel (frame m r c pos neg a (updated u) wide (weight u) 1 (low u) h
      (writes s [(47,.word (limit u)),(48,.flag false),(49,.word (product u)),(50,.flag true),
        (51,.word (capacity u)),(52,.flag false),(53,.word (initial u)),(54,.word (updated u))])) tail := by cbv

theorem short_positive (p : Nat → Option Fn) (u : Small) (fuel : Nat) (m : Input) (r c : Nat)
    (pos neg : List Nat) (b : Nat) (wide : Bool) (h : Nat) (s : Scratch) (tail : List Stmt) :
    Matrix.result p (fuel+12) (frame m r c pos neg (initial u) b wide (weight u) 0 (low u) h s)
      (Matrix.shortRow ++ tail) =
    Matrix.result p fuel (frame m r c pos neg (updated u) b wide (weight u) 0 (low u) h
      (writes s [(47,.word (limit u)),(48,.flag false),(49,.word (product u)),(50,.flag false),
        (55,.word (capacity u)),(56,.flag false),(57,.word (initial u)),(58,.word (updated u))])) tail := by cbv
end

private def nonzero (x : Nat) := Val.word x != Val.word 0

theorem presence (p : Nat → Option Fn) (pid fuel : Nat) (m : Input) (r c : Nat) (pos neg : List Nat)
    (a b : Nat) (wide : Bool) (w sg l h : Nat) (s : Scratch) (tail : List Stmt) :
    Matrix.result p (fuel+1) (frame m r c pos neg a b wide w sg l h s) (Matrix.wideRow pid ++ tail) =
    Matrix.result p fuel (frame m r c pos neg a b wide w sg l h (bindFlag s 59 (nonzero l)))
      ((Matrix.widePresence.drop 1) ++ (.branch (.copy 60) (Matrix.wideNonzero pid) [] :: tail)) := by cbv

private def present (s : Scratch) (lo hi : Bool) :=
  if lo then writes (bindFlag s 59 true) [(60,.flag true)]
  else writes (bindFlag s 59 false) [(61,.flag hi),(60,.flag hi)]

theorem presence_high (p : Nat → Option Fn) (pid fuel : Nat) (m : Input) (r c : Nat) (pos neg : List Nat)
    (a b : Nat) (wide : Bool) (w sg l h : Nat) (s : Scratch) (tail : List Stmt) (lo : Bool) :
    Matrix.result p (fuel+3) (frame m r c pos neg a b wide w sg l h (bindFlag s 59 lo))
      ((Matrix.widePresence.drop 1) ++ (.branch (.copy 60) (Matrix.wideNonzero pid) [] :: tail)) =
    Matrix.result p (if lo then fuel+1 else fuel) (frame m r c pos neg a b wide w sg l h (present s lo (nonzero h)))
      (.branch (.copy 60) (Matrix.wideNonzero pid) [] :: tail) := by cases lo <;> cbv

private theorem presence_route (p : Nat → Option Fn) (pid fuel : Nat) (m : Input) (r c : Nat) (pos neg : List Nat)
    (a b : Nat) (wide : Bool) (w sg l h : Nat) (s : Scratch) (tail : List Stmt) (lo hi : Bool) :
    Matrix.result p (fuel+1) (frame m r c pos neg a b wide w sg l h (present s lo hi))
      (.branch (.copy 60) (Matrix.wideNonzero pid) [] :: tail) =
    Matrix.result p fuel (frame m r c pos neg a b wide w sg l h (present s lo hi))
      ((if lo || hi then Matrix.wideNonzero pid else []) ++ tail) := by cases lo <;> cases hi <;> cbv

theorem routeWide (p : Nat → Option Fn) (pid fuel : Nat) (m : Input) (r c : Nat) (pos neg : List Nat)
    (a b : Nat) (wide : Bool) (w sg l h : Nat) (s : Scratch) (tail : List Stmt) :
    ∃ spent st, spent ≤ 5 ∧
      Matrix.result p (fuel+5) (frame m r c pos neg a b wide w sg l h s) (Matrix.wideRow pid ++ tail) =
      Matrix.result p (fuel+5-spent) (frame m r c pos neg a b wide w sg l h st)
        ((if l=0 ∧ h=0 then [] else Matrix.wideNonzero pid) ++ tail) := by
  rw [presence p pid (fuel+4), presence_high p pid (fuel+1)]
  cases lo : nonzero l <;> cases hi : nonzero h <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals first | rw [presence_route p pid (fuel+1)] | rw [presence_route p pid fuel]
  all_goals refine ⟨(if l=0 then 5 else 4), present s (nonzero l) (nonzero h), ?_, ?_⟩
  all_goals
    have lstat := lo
    have hstat := hi
    simp [nonzero,bne] at lstat hstat
    simp [lo,hi,lstat,hstat,show nonzero 0 = false by rfl]

theorem wide_negative (p : Nat → Option Fn) (pid fuel : Nat) (m : Input) (r c : Nat) (pos neg out : List Nat)
    (a b : Nat) (wide : Bool) (w l h : Nat) (s : Scratch) (tail : List Stmt) (ok : Bool)
    (child : observe p (fuel+4) pid [.words neg,.word l,.word h,.word w] (some 0) = some (.flag ok,some (.words out))) :
    Matrix.result p (fuel+8) (frame m r c pos neg a b wide w 1 l h s) (Matrix.wideNonzero pid ++ tail) =
    if ok then Matrix.result p (fuel+1) (frame m r c pos out a b true w 1 l h
      (writes s [(62,.flag true),(63,.flag true),(64,.flag true),(65,.flag false)])) tail
    else some (.flag false) := by
  have start (fuel' : Nat) :
      Matrix.result p (fuel'+3) (frame m r c pos neg a b wide w 1 l h s) (Matrix.wideNonzero pid ++ tail) =
      Matrix.result p fuel' (frame m r c pos neg a b true w 1 l h (bindFlag s 62 true)) (Matrix.wideNegative pid ++ tail) := by cbv
  rw [start (fuel+5)]
  unfold Matrix.result
  rw [show Matrix.wideNegative pid ++ tail = Stmt.call 63 pid [.mutable 21,.value (.copy 37),.value (.copy 40),.value (.copy 28)] ::
    ((Matrix.wideNegative pid).drop 1 ++ tail) by rfl,
    Product.invokeThree p (fuel+4) pid 63 21 _ _ _ _ _ _ _ _ _ _ _ (by cbv) (by cbv) (by cbv) (by cbv) (by cbv) (by cbv) child]
  cases ok <;> cbv

theorem wide_positive (p : Nat → Option Fn) (pid fuel : Nat) (m : Input) (r c : Nat) (pos neg out : List Nat)
    (a b : Nat) (wide : Bool) (w l h : Nat) (s : Scratch) (tail : List Stmt) (ok : Bool)
    (child : observe p (fuel+4) pid [.words pos,.word l,.word h,.word w] (some 0) = some (.flag ok,some (.words out))) :
    Matrix.result p (fuel+8) (frame m r c pos neg a b wide w 0 l h s) (Matrix.wideNonzero pid ++ tail) =
    if ok then Matrix.result p (fuel+1) (frame m r c out neg a b true w 0 l h
      (writes s [(62,.flag false),(66,.flag true),(67,.flag true),(68,.flag false)])) tail
    else some (.flag false) := by
  have start (fuel' : Nat) :
      Matrix.result p (fuel'+3) (frame m r c pos neg a b wide w 0 l h s) (Matrix.wideNonzero pid ++ tail) =
      Matrix.result p fuel' (frame m r c pos neg a b true w 0 l h (bindFlag s 62 false)) (Matrix.widePositive pid ++ tail) := by cbv
  rw [start (fuel+5)]
  unfold Matrix.result
  rw [show Matrix.widePositive pid ++ tail = Stmt.call 66 pid [.mutable 20,.value (.copy 37),.value (.copy 40),.value (.copy 28)] ::
    ((Matrix.widePositive pid).drop 1 ++ tail) by rfl,
    Product.invokeThree p (fuel+4) pid 66 20 _ _ _ _ _ _ _ _ _ _ _ (by cbv) (by cbv) (by cbv) (by cbv) (by cbv) (by cbv) child]
  cases ok <;> cbv

end NativeProof.MatrixAccumulate
