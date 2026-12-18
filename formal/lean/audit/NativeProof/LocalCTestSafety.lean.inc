import LocalCTestCondition

/-!
A direct memory interpretation computes only the demanded operands.
None means failed visibility, an uninitialized range or a failed
argument check. Safety requires no answer, trace, observed run,
or certificate about the inserted reads supplied by a caller.
-/
namespace NativeProof.LocalCTest
open LocalCFrame (Visible Memory Byte Role)
open LocalCEvaluation (Tree Event Policy Files Inserts Eval Ready)

def word (v : Visible) (m : Memory) (p n : Nat) := (bytes v m p n).map little

def operand (v : Visible) (m : Memory) : Scalar → Option Nat
  | .lit n => some n
  | .load p n => word v m p n
  | .field slot off n => (word v m slot 8).bind fun base => word v m (base+off) n

def cmpValue (v : Visible) (m : Memory) (wrap : Bool) (l r n : Scalar) :=
  (operand v m l).bind fun a => (operand v m r).bind fun b =>
  (operand v m n).bind fun c =>
    if wrap && !compareOK a b c then none
    else (bytes v m a c).bind fun xs => (bytes v m b c).bind fun ys => some (xs != ys)

def result (v : Visible) (m : Memory) : Test → Option Bool
  | .truth x => (operand v m x).bind fun a => some (a != 0)
  | .neg x => (result v m x).bind fun a => some (!a)
  | .eq x y => (operand v m x).bind fun a => (operand v m y).bind fun b => some (a == b)
  | .ge x y => (operand v m x).bind fun a => (operand v m y).bind fun b => some (decide (a ≥ b))
  | .lt x y => (operand v m x).bind fun a => (operand v m y).bind fun b => some (decide (a < b))
  | .both x y => (result v m x).bind fun b => if b then result v m y else some false
  | .either x y => (result v m x).bind fun b => if b then some true else result v m y
  | .cmp l r n => cmpValue v m false l r n
  | .lookupCompare l r n => cmpValue v m true l r n
  | .guard _ t => result v m t
  | .limit _ l r t => (operand v m l).bind fun _ => (operand v m r).bind fun _ => result v m t
  | .predicate site i l r t =>
    (operand v m i).bind fun j => (operand v m l).bind fun x => (operand v m r).bind fun y =>
    (result v m t).bind fun b => if predicateOK site j x y then some b else none

def Safe (v : Visible) (m : Memory) (t : Test) := ∃ b, result v m t = some b

variable {v : Visible} {m : Memory}

theorem val_fetch (role : Role) (p n : Nat) :
    (fetch role p n).val v m = bytes v m p n := by
  simp [fetch, Read.val]

theorem val_loadWord (role : Role) (p n : Nat) :
    (loadWord role p n).val v m = word v m p n := by
  simp only [loadWord, Read.val_seq, val_fetch, Read.val, word]
  cases bytes v m p n <;> rfl

theorem val_scalar (role : Role) (x : Scalar) :
    (scalar role x).val v m = operand v m x := by
  cases x <;> simp only [scalar, operand, Read.val_seq, val_loadWord, Read.val]

theorem val_compare (o : Permutation) (wrap : Bool) (l r n : Scalar) :
    (compare o wrap l r n).val v m = cmpValue v m wrap l r n := by
  simp only [compare, cmpValue, val_three, val_scalar]
  congr 1
  funext a
  congr 1
  funext b
  congr 1
  funext c
  split <;> simp only [Read.val, memcmp, Read.val_seq, val_fetch]

theorem val_generate (o : Order) (t : Test) :
    (generate o t).val v m = result v m t := by
  induction t with
  | both _ _ x y | either _ _ x y =>
    simp only [generate, Read.val_seq, x, result]
    congr 1
    funext b
    cases b <;> simp [Read.val, y]
  | predicate _ _ _ _ _ ih =>
    simp only [generate, val_four, val_scalar, ih, result]
    congr 1
    funext j
    congr 1
    funext x
    congr 1
    funext y
    congr 1
    funext b
    split <;> rfl
  | _ => simp_all [generate, result, Read.val, Read.val_seq, binary,
        val_scalar, val_two, val_three, val_compare]

theorem safety {t : Test} (p : Policy) (f : Files) (o : Order)
    (safe : Safe v m t) : Ready p (run v o t) m f := by
  obtain ⟨b, h⟩ := safe
  have got := (val_generate o t).trans h
  obtain ⟨events, exec⟩ := Read.exec (k := Tree.done) got (Eval.done (p := p) (f := f))
  exact LocalCEvaluation.necessary (insertion v o t) exec

run_cmd do
  checkNativeProofAxioms ``val_fetch
  checkNativeProofAxioms ``val_loadWord
  checkNativeProofAxioms ``val_scalar
  checkNativeProofAxioms ``val_compare
  checkNativeProofAxioms ``val_generate
  checkNativeProofAxioms ``safety

end NativeProof.LocalCTest
