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

def initial (u : Small) := u.initial
def low (u : Small) := u.low
def weight (u : Small) := u.weight
def product (u : Small) := low u * weight u
def updated (u : Small) := initial u + product u

section
attribute [local cbv_opaque] initial low weight product updated
@[local cbv_eval] private theorem multiplySmall (u : Small) :
    binary .mul (.word (low u)) (.word (weight u)) = some (.word (product u)) := by
  change ((do guard (low u * weight u < 2^64); return Val.word (product u)) : Option Val) = _
  simp [guard,show low u * weight u < 2^64 from u.productFits]
@[local cbv_eval] private theorem addSmall (u : Small) :
    binary .add (.word (initial u)) (.word (product u)) = some (.word (updated u)) :=
  checked_add _ _ u.sumFits

theorem short_negative (p : Nat → Option Fn) (u : Small) (fuel : Nat) (m : Input) (r c : Nat)
    (pos neg : List Nat) (a : Nat) (wide : Bool) (h : Nat) (s : Scratch) (tail : List Stmt) :
    Matrix.result p (fuel+6) (frame m r c pos neg a (initial u) wide (weight u) 1 (low u) h s)
      (Matrix.shortRow ++ tail) =
    Matrix.result p fuel (frame m r c pos neg a (updated u) wide (weight u) 1 (low u) h
      (writes s [(45,.flag true),(46,.word (initial u)),(47,.word (product u)),(48,.word (updated u))])) tail := by cbv

theorem short_positive (p : Nat → Option Fn) (u : Small) (fuel : Nat) (m : Input) (r c : Nat)
    (pos neg : List Nat) (b : Nat) (wide : Bool) (h : Nat) (s : Scratch) (tail : List Stmt) :
    Matrix.result p (fuel+6) (frame m r c pos neg (initial u) b wide (weight u) 0 (low u) h s)
      (Matrix.shortRow ++ tail) =
    Matrix.result p fuel (frame m r c pos neg (updated u) b wide (weight u) 0 (low u) h
      (writes s [(45,.flag false),(49,.word (initial u)),(50,.word (product u)),(51,.word (updated u))])) tail := by cbv
end

private def nonzero (x : Nat) := Val.word x != Val.word 0

theorem presence (p : Nat → Option Fn) (pid fuel : Nat) (m : Input) (r c : Nat) (pos neg : List Nat)
    (a b : Nat) (wide : Bool) (w sg l h : Nat) (s : Scratch) (tail : List Stmt) :
    Matrix.result p (fuel+1) (frame m r c pos neg a b wide w sg l h s) (Matrix.wideRow pid ++ tail) =
    Matrix.result p fuel (frame m r c pos neg a b wide w sg l h (bindFlag s 52 (nonzero l)))
      ((Matrix.widePresence.drop 1) ++ (.branch (.copy 53) (Matrix.wideNonzero pid) [] :: tail)) := by cbv

private def present (s : Scratch) (lo hi : Bool) :=
  if lo then writes (bindFlag s 52 true) [(53,.flag true)]
  else writes (bindFlag s 52 false) [(54,.flag hi),(53,.flag hi)]

theorem presence_high (p : Nat → Option Fn) (pid fuel : Nat) (m : Input) (r c : Nat) (pos neg : List Nat)
    (a b : Nat) (wide : Bool) (w sg l h : Nat) (s : Scratch) (tail : List Stmt) (lo : Bool) :
    Matrix.result p (fuel+3) (frame m r c pos neg a b wide w sg l h (bindFlag s 52 lo))
      ((Matrix.widePresence.drop 1) ++ (.branch (.copy 53) (Matrix.wideNonzero pid) [] :: tail)) =
    Matrix.result p (if lo then fuel+1 else fuel) (frame m r c pos neg a b wide w sg l h (present s lo (nonzero h)))
      (.branch (.copy 53) (Matrix.wideNonzero pid) [] :: tail) := by cases lo <;> cbv

private theorem presence_route (p : Nat → Option Fn) (pid fuel : Nat) (m : Input) (r c : Nat) (pos neg : List Nat)
    (a b : Nat) (wide : Bool) (w sg l h : Nat) (s : Scratch) (tail : List Stmt) (lo hi : Bool) :
    Matrix.result p (fuel+1) (frame m r c pos neg a b wide w sg l h (present s lo hi))
      (.branch (.copy 53) (Matrix.wideNonzero pid) [] :: tail) =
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
      (writes s [(55,.flag true),(56,.flag true),(57,.flag true),(58,.flag false)])) tail
    else some (.flag false) := by
  have start (fuel' : Nat) :
      Matrix.result p (fuel'+3) (frame m r c pos neg a b wide w 1 l h s) (Matrix.wideNonzero pid ++ tail) =
      Matrix.result p fuel' (frame m r c pos neg a b true w 1 l h (bindFlag s 55 true)) (Matrix.wideNegative pid ++ tail) := by cbv
  rw [start (fuel+5)]
  unfold Matrix.result
  rw [show Matrix.wideNegative pid ++ tail = Stmt.call 56 pid [.mutable 19,.value (.copy 35),.value (.copy 38),.value (.copy 26)] ::
    ((Matrix.wideNegative pid).drop 1 ++ tail) by rfl,
    Product.invokeThree p (fuel+4) pid 56 19 _ _ _ _ _ _ _ _ _ _ _ (by cbv) (by cbv) (by cbv) (by cbv) (by cbv) (by cbv) child]
  cases ok <;> cbv

theorem wide_positive (p : Nat → Option Fn) (pid fuel : Nat) (m : Input) (r c : Nat) (pos neg out : List Nat)
    (a b : Nat) (wide : Bool) (w l h : Nat) (s : Scratch) (tail : List Stmt) (ok : Bool)
    (child : observe p (fuel+4) pid [.words pos,.word l,.word h,.word w] (some 0) = some (.flag ok,some (.words out))) :
    Matrix.result p (fuel+8) (frame m r c pos neg a b wide w 0 l h s) (Matrix.wideNonzero pid ++ tail) =
    if ok then Matrix.result p (fuel+1) (frame m r c out neg a b true w 0 l h
      (writes s [(55,.flag false),(59,.flag true),(60,.flag true),(61,.flag false)])) tail
    else some (.flag false) := by
  have start (fuel' : Nat) :
      Matrix.result p (fuel'+3) (frame m r c pos neg a b wide w 0 l h s) (Matrix.wideNonzero pid ++ tail) =
      Matrix.result p fuel' (frame m r c pos neg a b true w 0 l h (bindFlag s 55 false)) (Matrix.widePositive pid ++ tail) := by cbv
  rw [start (fuel+5)]
  unfold Matrix.result
  rw [show Matrix.widePositive pid ++ tail = Stmt.call 59 pid [.mutable 18,.value (.copy 35),.value (.copy 38),.value (.copy 26)] ::
    ((Matrix.widePositive pid).drop 1 ++ tail) by rfl,
    Product.invokeThree p (fuel+4) pid 59 18 _ _ _ _ _ _ _ _ _ _ _ (by cbv) (by cbv) (by cbv) (by cbv) (by cbv) (by cbv) child]
  cases ok <;> cbv

end NativeProof.MatrixAccumulate
