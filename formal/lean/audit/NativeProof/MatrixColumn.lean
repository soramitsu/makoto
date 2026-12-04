import audit.NativeProof.Matrix
import audit.NativeProof.MatrixRead

namespace NativeProof.MatrixColumn
open CoreExec
open Matrix (frame result checkColumn)
open Comparison (Scratch Digits)
open ProductLoop (writes)
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def valid (col positive negative : Nat) : Prop :=
  if col = 0 then positive < negative else positive = negative

private def later (n delta : Nat) := n + delta + 1
private theorem order (a b : Nat) : a = b ∨ (∃ d, a = later b d) ∨ (∃ d, b = later a d) := by
  by_cases h : a=b
  · exact Or.inl h
  · by_cases less : a<b
    · exact Or.inr (Or.inr ⟨b-a-1, by unfold later; omega⟩)
    · exact Or.inr (Or.inl ⟨a-b-1, by unfold later; omega⟩)

private def passed (s : Scratch) (first : Bool) : Scratch :=
  if first then writes s [(64,.flag true),(65,.flag true),(67,.flag false),(66,.flag false),
    (69,.flag false),(70,.flag false),(68,.flag false)]
  else writes s [(64,.flag true),(65,.flag false),(66,.flag false),
    (69,.flag true),(71,.flag false),(70,.flag false),(68,.flag false)]

section
attribute [local cbv_opaque] later
@[local cbv_eval] private theorem le_self_word (n : Nat) :
    binary .le (.word n) (.word n) = some (.flag true) := by
  change some (Val.flag (decide (n ≤ n))) = _
  simp
@[local cbv_eval] private theorem ne_self_word (n : Nat) :
    binary .ne (.word n) (.word n) = some (.flag false) := by simp [binary, bne]
@[local cbv_eval] private theorem le_next (n d : Nat) :
    binary .le (.word n) (.word (later n d)) = some (.flag true) := by
  change some (Val.flag (decide (n ≤ later n d))) = _
  simp [show n ≤ later n d by unfold later; omega]
@[local cbv_eval] private theorem le_previous (n d : Nat) :
    binary .le (.word (later n d)) (.word n) = some (.flag false) := by
  change some (Val.flag (decide (later n d ≤ n))) = _
  simp [show ¬later n d ≤ n by unfold later; omega]
@[local cbv_eval] private theorem ne_next (n d : Nat) :
    binary .ne (.word n) (.word (later n d)) = some (.flag true) := by
  simp [binary, bne, show n ≠ later n d by unfold later; omega]
@[local cbv_eval] private theorem ne_previous (n d : Nat) :
    binary .ne (.word (later n d)) (.word n) = some (.flag true) := by
  simp [binary, bne, show later n d ≠ n by unfold later; omega]

theorem short_column (p : Nat → Option Fn) (aid gid col fuel a b : Nat) (pos neg : List Nat) (s : Scratch)
    (tail : List Stmt) :
    result p (fuel+13) (frame col pos neg a b false s) (checkColumn aid gid ++ tail) =
      if (if col=0 then decide (a<b) else decide (a=b)) then
        result p (fuel+1) (frame col pos neg a b false (passed s (col == 0))) tail
      else some (.flag false) := by
  rcases order a b with h | ⟨d,h⟩ | ⟨d,h⟩
  · subst b
    cases col <;> simp only [Nat.lt_irrefl, decide_false, Nat.succ_ne_zero, ↓reduceIte, decide_true]
      <;> cbv
  · subst a
    have ne : later b d ≠ b := by unfold later; omega
    have lt : ¬later b d < b := by unfold later; omega
    cases col <;> simp only [lt, ne, decide_false, Nat.succ_ne_zero, ↓reduceIte]
      <;> cbv
  · subst b
    have ne : a ≠ later a d := by unfold later; omega
    have lt : a < later a d := by unfold later; omega
    cases col <;> simp only [lt, ne, decide_true, decide_false, Nat.succ_ne_zero, ↓reduceIte]
      <;> cbv
end

private theorem shortFrame (m : MatrixWire.Input) (r : Nat) (s : Scratch) (first : Bool)
    (c a b : Nat) (pos neg : List Nat) :
    frame c pos neg a b false (passed (MatrixRead.inputs m r s) first) =
      MatrixRead.frame m r c pos neg a b false (passed s first) := by cases first <;> cbv

theorem short_accepts (p : Nat → Option Fn) (aid gid fuel c a b : Nat) (m : MatrixWire.Input)
    (r : Nat) (s : Scratch) (pos neg : List Nat) (tail : List Stmt)
    (ok : result p (fuel+13) (MatrixRead.frame m r c pos neg a b false s) (Matrix.checkColumn aid gid ++ tail) =
      some (.flag true)) :
    valid c a b ∧ ∃ ts, result p (fuel+1) (MatrixRead.frame m r c pos neg a b false ts) tail = some (.flag true) := by
  unfold MatrixRead.frame at ok
  rw [short_column] at ok
  rw [shortFrame] at ok
  generalize h : (if c=0 then decide (a<b) else decide (a=b)) = bit at ok
  cases bit with
  | false => simp at ok
  | true =>
    refine ⟨?_,⟨_,ok⟩⟩
    by_cases first : c=0 <;> simpa only [valid,first,↓reduceIte,decide_eq_true_eq] using h

private theorem selectWide (p : Nat → Option Fn) (fuel aid gid col : Nat) (pos neg : List Nat)
    (a b : Nat) (s : Scratch) (tail : List Stmt) :
    result p (fuel+2) (frame col pos neg a b true s) (checkColumn aid gid ++ tail) =
    result p fuel (frame col pos neg a b true (writes s [(64,.flag false)])) (Matrix.wideCheck aid gid ++ tail) := by cbv

private theorem addPositive (p : Nat → Option Fn) (fuel aid gid col : Nat) (pos neg out : List Nat)
    (a b : Nat) (ok : Bool) (s : Scratch) (tail : List Stmt)
    (child : observe p (fuel+1) aid [.words pos,.word 0,.word a] (some 0) = some (.flag ok,some (.words out))) :
    result p (fuel+2) (frame col pos neg a b true s) (Matrix.wideCheck aid gid ++ tail) =
    result p fuel (frame col out neg a b true (writes s [(72,.flag ok),(73,.flag ok)]))
      (Matrix.negativeCall aid :: (Matrix.bothAdded gid ++ tail)) := by
  unfold result
  rw [show Matrix.wideCheck aid gid ++ tail =
    Matrix.positiveCall aid :: .letv 73 (.use (.copy 72)) :: Matrix.negativeCall aid :: (Matrix.bothAdded gid ++ tail) by rfl]
  unfold Matrix.positiveCall
  rw [Product.invokeAt p (fuel+1) aid 72 18 _ _ _ _ _ _ _ _ _ (by cbv) (by cbv) (by cbv) (by cbv) (by cbv) child]
  cbv

private theorem addNegative (p : Nat → Option Fn) (fuel aid gid col : Nat) (pos neg out : List Nat)
    (a b : Nat) (ok : Bool) (s : Scratch) (tail : List Stmt)
    (child : observe p fuel aid [.words neg,.word 0,.word b] (some 0) = some (.flag ok,some (.words out))) :
    result p (fuel+1) (frame col pos neg a b true s) (Matrix.negativeCall aid :: (Matrix.bothAdded gid ++ tail)) =
    result p fuel (frame col pos out a b true (writes s [(74,.flag ok)])) (Matrix.bothAdded gid ++ tail) := by
  unfold result Matrix.negativeCall
  rw [Product.invokeAt p fuel aid 74 19 _ _ _ _ _ _ _ _ _ (by cbv) (by cbv) (by cbv) (by cbv) (by cbv) child]
  cbv

private def flags (s : Scratch) (pos neg : Bool) :=
  writes (writes s [(72,.flag pos),(73,.flag pos)]) [(74,.flag neg)]
private def bothOK (s : Scratch) :=
  writes (flags s true true) [(75,.flag true),(76,.flag false),(78,.flag false),(77,.flag false)]

private theorem checkMerges (p : Nat → Option Fn) (fuel gid col : Nat) (pos neg : List Nat) (a b : Nat)
    (positive negative : Bool) (s : Scratch) (tail : List Stmt) :
    result p (fuel+7) (frame col pos neg a b true (flags s positive negative)) (Matrix.bothAdded gid ++ tail) =
    if positive && negative then
      result p (fuel+1) (frame col pos neg a b true (bothOK s)) (Matrix.compareWide gid ++ tail)
    else some (.flag false) := by cases positive <;> cases negative <;> cbv

private theorem compareZero (p : Nat → Option Fn) (fuel gid : Nat) (pos neg : List Nat) (a b : Nat)
    (s : Scratch) (tail : List Stmt) :
    result p (fuel+2) (frame 0 pos neg a b true s) (Matrix.compareWide gid ++ tail) =
    result p fuel (frame 0 pos neg a b true (writes s [(79,.flag true)])) (Matrix.compareConst gid ++ tail) := by cbv

private theorem compareLater (p : Nat → Option Fn) (fuel gid col : Nat) (pos neg : List Nat) (a b : Nat)
    (s : Scratch) (tail : List Stmt) :
    result p (fuel+2) (frame (col+1) pos neg a b true s) (Matrix.compareWide gid ++ tail) =
    result p fuel (frame (col+1) pos neg a b true (writes s [(79,.flag false)])) (Matrix.compareVar ++ tail) := by cbv

private theorem ordered (p : Nat → Option Fn) (fuel gid : Nat) (pos neg : List Nat) (a b : Nat)
    (s : Scratch) (tail : List Stmt) (ok : Bool)
    (child : observe p (fuel+3) gid [.words neg,.words pos] none = some (.flag ok,none)) :
    result p (fuel+4) (frame 0 pos neg a b true s) (Matrix.compareConst gid ++ tail) =
    if ok then result p (fuel+1) (frame 0 pos neg a b true (writes s [(80,.flag true),(81,.flag false)])) tail
    else some (.flag false) := by
  unfold result
  rw [show Matrix.compareConst gid ++ tail = Matrix.orderCall gid :: .letv 81 (.neg (.copy 80)) ::
    .branch (.copy 81) [.ret (.const (.flag false))] [] :: tail by rfl]
  unfold Matrix.orderCall
  rw [Product.invokeRead p (fuel+3) gid 80 19 18 _ _ _ _ _ (by cbv) (by cbv) (by cbv) child]
  cases ok <;> cbv

private theorem varGuard (p : Nat → Option Fn) (fuel col : Nat) (pos neg : List Nat) (a b : Nat)
    (s : Scratch) (tail : List Stmt) :
    result p (fuel+1) (frame col pos neg a b true s) (Matrix.compareVar ++ tail) =
    result p fuel (frame col pos neg a b true (writes s [(82,.flag (Val.words neg != Val.words pos))]))
      (.branch (.copy 82) [.ret (.const (.flag false))] [] :: tail) := by cbv

private theorem varBranch (p : Nat → Option Fn) (fuel col : Nat) (pos neg : List Nat) (a b : Nat)
    (s : Scratch) (tail : List Stmt) (different : Bool) :
    result p (fuel+2) (frame col pos neg a b true (writes s [(82,.flag different)]))
      (.branch (.copy 82) [.ret (.const (.flag false))] [] :: tail) =
    if different then some (.flag false)
    else result p (fuel+1) (frame col pos neg a b true (writes s [(82,.flag false)])) tail := by
  cases different <;> cbv


private def boundedDigits (x : Digits) : Digits :=
  ⟨x.a % Limbs.base,x.b % Limbs.base,x.c % Limbs.base,x.d % Limbs.base,
   x.e % Limbs.base,x.f % Limbs.base,x.g % Limbs.base⟩

private theorem merged_value (x : Digits) (v : Nat) (ok : (Addition.model 7 x 0 v).1=0) :
    Limbs.eval (Addition.normalized (Addition.model 7 x 0 v).2) =
    Limbs.eval (Addition.normalized x) + v := by
  simpa only [ok, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.one_mul] using
    Addition.conservation 7 x 0 v (by decide)

private theorem passZero (m : MatrixWire.Input) (r : Nat) (s : Scratch) (pos neg : List Nat) (a b : Nat) :
    frame 0 pos neg a b true (writes (writes (bothOK (writes (MatrixRead.inputs m r s) [(64,.flag false)])) [(79,.flag true)])
      [(80,.flag true),(81,.flag false)]) =
    frame 0 pos neg a b true (MatrixRead.inputs m r (writes (writes (bothOK (writes s [(64,.flag false)])) [(79,.flag true)])
      [(80,.flag true),(81,.flag false)])) := by
  cbv

private theorem passLater (m : MatrixWire.Input) (r : Nat) (s : Scratch) (c : Nat) (pos neg : List Nat) (a b : Nat) :
    frame (c+1) pos neg a b true (writes (writes (bothOK (writes (MatrixRead.inputs m r s) [(64,.flag false)])) [(79,.flag false)])
      [(82,.flag false)]) =
    frame (c+1) pos neg a b true (MatrixRead.inputs m r (writes (writes (bothOK (writes s [(64,.flag false)])) [(79,.flag false)])
      [(82,.flag false)])) := by
  cbv

/-- Acceptance after a wide column requires both final carries to fit.
The constant must be strictly negative and every variable column must
cancel. The surviving continuation starts from the actual mutated frame. -/
theorem wide_accepts (p : Nat → Option Fn) (aid gid col extra a b : Nat)
    (adder : p aid = some Addition.compiled) (cmp : p gid = some Comparison.compiled)
    (pos neg : Digits) (sa : a < 2^64) (sb : b < 2^64) (m : MatrixWire.Input) (r : Nat) (s : Scratch) (tail : List Stmt)
    (accept : result p (extra+200) (MatrixRead.frame m r col (Addition.normalized pos) (Addition.normalized neg) a b true s)
      (checkColumn aid gid ++ tail) = some (.flag true)) :
    valid col (Limbs.eval (Addition.normalized pos)+a) (Limbs.eval (Addition.normalized neg)+b) ∧
    ∃ remaining pos' neg' st, extra+184 ≤ remaining ∧ remaining < extra+200 ∧
      result p remaining (MatrixRead.frame m r col pos' neg' a b true st) tail = some (.flag true) := by
  let mergedPos := Addition.model 7 pos 0 a
  let n := Addition.model 7 neg 0 b
  unfold MatrixRead.frame at accept
  rw [selectWide p (extra+198)] at accept
  have ap := Addition.all_digits p aid adder pos 0 a (extra+47) sa
  rw [addPositive p (extra+196) aid gid col _ _ _ a b _ _ tail ap] at accept
  have an := Addition.all_digits p aid adder neg 0 b (extra+45) sb
  rw [addNegative p (extra+195) aid gid col _ _ _ a b _ _ tail an] at accept
  change result p (extra+195) (frame col (Addition.normalized mergedPos.2) (Addition.normalized n.2) a b true
    (flags (writes (MatrixRead.inputs m r s) [(64,.flag false)]) (decide (mergedPos.1=0)) (decide (n.1=0)))) (Matrix.bothAdded gid ++ tail) = _ at accept
  rw [checkMerges p (extra+188)] at accept
  by_cases pm : mergedPos.1=0 <;> by_cases nm : n.1=0
  all_goals simp only [pm, nm, decide_true, decide_false, Bool.true_and, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Val.flag.injEq] at accept
  have pv := merged_value pos a pm
  have nv := merged_value neg b nm
  change Limbs.eval (Addition.normalized mergedPos.2) = _ at pv
  change Limbs.eval (Addition.normalized n.2) = _ at nv
  cases col with
  | zero =>
    rw [compareZero p (extra+187)] at accept
    have child := Comparison.word_order p gid cmp (boundedDigits n.2) (boundedDigits mergedPos.2) (extra+93)
      (Addition.normal n.2) (Addition.normal mergedPos.2)
    change observe p (extra+186) gid [.words (Addition.normalized n.2),.words (Addition.normalized mergedPos.2)] none =
      some (.flag (Limbs.eval (Addition.normalized mergedPos.2) < Limbs.eval (Addition.normalized n.2)),none) at child
    rw [ordered p (extra+183) gid _ _ a b _ _ _ child] at accept
    by_cases correct : Limbs.eval (Addition.normalized mergedPos.2) < Limbs.eval (Addition.normalized n.2)
    · simp only [correct, decide_true, ↓reduceIte] at accept
      rw [passZero] at accept
      exact ⟨by simpa [valid, pv, nv] using correct,
        ⟨_,_,_,_,Nat.le_refl _, by omega, accept⟩⟩
    · simp [correct] at accept
  | succ col =>
    rw [compareLater p (extra+187), varGuard p (extra+186), varBranch p (extra+184)] at accept
    by_cases same : Addition.normalized n.2 = Addition.normalized mergedPos.2
    · have e : (Val.words (Addition.normalized n.2) != Val.words (Addition.normalized mergedPos.2)) = false := by simp [same]
      rw [e] at accept
      change result p (extra+185) (frame (col+1) _ _ _ _ _ _) tail = _ at accept
      rw [passLater] at accept
      refine ⟨?_,⟨_,_,_,_, by omega, by omega, accept⟩⟩
      change Limbs.eval (Addition.normalized pos)+a = Limbs.eval (Addition.normalized neg)+b
      rw [← pv, ← nv, same]
    · have e : (Val.words (Addition.normalized n.2) != Val.words (Addition.normalized mergedPos.2)) = true := by
        simp [bne, same]
      simp [e] at accept

end NativeProof.MatrixColumn
