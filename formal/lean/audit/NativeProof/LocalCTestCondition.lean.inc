import LocalCTestOrder

/-!
C condition operands for the table harness. Tests produce the Boolean
interpretation of a C scalar, so !, !!, && and || consume truth exactly
once. The caller uses memcmp only via its equality-to-zero test. Each
library read checks a complete byte range, with no disjointness demand.

The probe contracts here concern the caller's operands and results.
Their row, clock, file, and private I/O work is assumed successful and
invisible to the caller. The predicate index, site, length and comparison
range guards are part of the execution below.
-/
namespace NativeProof.LocalCTest
open LocalCFrame (Visible Memory Byte Role)
open LocalCEvaluation (Tree Event Policy Files Inserts Eval Ready)

inductive Scalar where
  | lit (n : Nat)
  | load (address width : Nat)
  | field (pointerSlot offset width : Nat)
  deriving DecidableEq

inductive Test where
  | truth (x : Scalar)
  | neg (x : Test)
  | eq (x y : Scalar)
  | ge (x y : Scalar)
  | lt (x y : Scalar)
  | both (x y : Test)
  | either (x y : Test)
  | cmp (left right n : Scalar)
  | lookupCompare (left right n : Scalar)
  | guard (site : Nat) (body : Test)
  | limit (site : Nat) (left right : Scalar) (body : Test)
  | predicate (site : Nat) (index left right : Scalar) (body : Test)
  deriving DecidableEq

def erase : Test → Test
  | .guard _ b | .limit _ _ _ b | .predicate _ _ _ _ b => erase b
  | .lookupCompare l r n => .cmp l r n
  | .neg b => .neg (erase b)
  | .both a b => .both (erase a) (erase b)
  | .either a b => .either (erase a) (erase b)
  | t => t

def little (bs : List Byte) := bs.foldr (fun x acc => x.val + 256 * acc) 0

def loadWord (role : Role) (p n : Nat) : Read Nat :=
  (fetch role p n).seq fun bs => .done (little bs)

def scalar (role : Role) : Scalar → Read Nat
  | .lit n => .done n
  | .load p n => loadWord role p n
  | .field slot off n => (loadWord role slot 8).seq fun base => loadWord role (base+off) n

def binary (o : Permutation) (f : Nat → Nat → Bool) (x y : Scalar) :=
  two o (scalar .program x) (scalar .program y) fun a b => .done (f a b)

def compareOK (l r n : Nat) : Bool := decide (l ≠ 0 ∧ r ≠ 0 ∧ 0 < n ∧ n ≤ 8)

def predicateOK (site index stored query : Nat) : Bool :=
  decide (index < 8 ∧ 1 ≤ site ∧ site ≤ 3 ∧ stored ≤ 8 ∧ query ≤ 8)

def memcmp (l r n : Nat) : Read Bool :=
  (fetch .program l n).seq fun xs =>
  (fetch .program r n).seq fun ys => .done (xs != ys)

def compare (o : Permutation) (wrap : Bool) (l r n : Scalar) :=
  three o (scalar .program l) (scalar .program r) (scalar .program n) fun a b c =>
    if wrap && !compareOK a b c then Read.fail else memcmp a b c

-- Tag 0 selects binary comparison order. Tag 4 selects memcmp argument
-- order. The remaining tags are the predicate and limit site numbers.
def generate (o : Order) : Test → Read Bool
  | .truth x => (scalar .program x).seq fun v => .done (v != 0)
  | .neg t => (generate o t).seq fun b => .done (!b)
  | .eq x y => binary (o 0) (· == ·) x y
  | .ge x y => binary (o 0) (fun a b => decide (a ≥ b)) x y
  | .lt x y => binary (o 0) (fun a b => decide (a < b)) x y
  | .both x y => (generate o x).seq fun b => if b then generate o y else .done false
  | .either x y => (generate o x).seq fun b => if b then .done true else generate o y
  | .cmp l r n => compare (o 4) false l r n
  | .lookupCompare l r n => compare (o 4) true l r n
  | .guard _ t => (generate o t).seq fun b => .done b
  | .limit site l r t =>
    three (o site) (scalar .probe l) (scalar .probe r) (generate o t) fun _ _ b => .done b
  | .predicate site i l r t =>
    four (o site) (scalar .probe i) (scalar .probe l) (scalar .probe r) (generate o t)
      fun j x y b => if predicateOK site j x y then .done b else .fail

def run (v : Visible) (o : Order) (t : Test) : Tree Bool :=
  (generate o t).emit v Tree.done

variable {v : Visible} {m : Memory}

theorem scalar_kept (x : Scalar) :
    Twin v (scalar .program x) (scalar .program x) := by
  have word : ∀ p n, Twin v (loadWord .program p n) (loadWord .program p n) :=
    fun p n => (Twin.fetch p n).same fun _ => Twin.ret rfl
  cases x with
  | lit => exact Twin.ret rfl
  | load => exact word _ _
  | field => exact (word _ _).same fun _ => word _ _

theorem scalar_added (x : Scalar) :
    Twin v (.done 0) (scalar .probe x) (fun _ _ => True) := by
  cases x with
  | lit => exact Twin.ret trivial
  | load => exact Twin.skip fun _ => Twin.ret trivial
  | field => exact Twin.skip fun _ => Twin.skip fun _ => Twin.ret trivial

theorem binary_kept (o : Permutation) (f : Nat → Nat → Bool) (x y : Scalar) :
    Twin v (binary o f x y) (binary o f x y) := by
  apply Twin.two o (scalar_kept x) (scalar_kept y)
  rintro _ _ _ _ rfl rfl
  exact Twin.ret rfl

theorem compare_insert (o : Permutation) (wrap : Bool) (l r n : Scalar) :
    Twin v (compare o false l r n) (compare o wrap l r n) := by
  apply Twin.three o (scalar_kept l) (scalar_kept r) (scalar_kept n)
  rintro a _ b _ c _ rfl rfl rfl
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · exact Twin.stop
  · exact (Twin.fetch a c).same fun _ => (Twin.fetch b c).same fun _ => Twin.ret rfl

theorem generate_insert (o : Order) (t : Test) :
    Twin v (generate o (erase t)) (generate o t) := by
  induction t with
  | truth x => exact (scalar_kept x).same fun _ => Twin.ret rfl
  | neg _ ih => exact ih.same fun _ => Twin.ret rfl
  | eq | ge | lt => simp only [erase, generate]; apply binary_kept
  | both _ _ ia ib =>
    simp only [erase, generate]
    apply ia.same
    intro b
    split
    · exact ib
    · exact Twin.ret rfl
  | either _ _ ia ib =>
    simp only [erase, generate]
    apply ia.same
    intro b
    split
    · exact Twin.ret rfl
    · exact ib
  | cmp | lookupCompare => simp only [erase, generate]; apply compare_insert
  | guard _ _ ih => simpa only [erase, generate, Read.seq_done] using ih
  | limit site l r t ih =>
    have ok := Twin.three (E := Eq) (k := fun _ _ b => .done b)
      (l := fun _ _ b => .done b) (o site) (scalar_added l) (scalar_added r) ih
      (fun _ _ _ _ _ _ _ _ eq => Twin.ret eq)
    simpa only [three_dummy, Read.seq_done, erase, generate] using ok
  | predicate site i l r t ih =>
    have ok := Twin.four (E := Eq) (k := fun _ _ _ b => .done b)
      (l := fun j x y b => if predicateOK site j x y then .done b else .fail)
      (o site) (scalar_added i) (scalar_added l) (scalar_added r) ih (by
        intro _ j _ x _ y _ b _ _ _ eq
        dsimp only
        split
        · exact Twin.ret eq
        · exact Twin.stop)
    simpa only [four_dummy, Read.seq_done, erase, generate] using ok

theorem insertion (v : Visible) (o : Order) (t : Test) :
    Inserts v (run v o (erase t)) (run v o t) := by
  apply generate_insert o t Tree.done Tree.done
  rintro _ _ rfl
  exact .done

run_cmd do
  checkNativeProofAxioms ``scalar_kept
  checkNativeProofAxioms ``scalar_added
  checkNativeProofAxioms ``binary_kept
  checkNativeProofAxioms ``compare_insert
  checkNativeProofAxioms ``generate_insert
  checkNativeProofAxioms ``insertion

end NativeProof.LocalCTest
