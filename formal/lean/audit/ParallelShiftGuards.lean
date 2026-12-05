import Lean

namespace Makoto.ParallelShiftGuard

inductive Arg where | first | second deriving DecidableEq
inductive Direction where | left | right deriving DecidableEq
structure Step where
  direction : Direction
  arg : Arg
  mask : Nat
  deriving DecidableEq
structure Plan where
  bounds : List (Arg × Nat)
  steps : List Step
  deriving DecidableEq

def readArg (a b : BitVec 32) : Arg → Nat
  | .first => a.toNat | .second => b.toNat

-- The emitter computes with uint64_t operands, then narrows after each step.
-- A C shift by 64 or more has no defined result.
def shift (w : Nat) (x k : Nat) (d : Direction) : Option Nat :=
  if k < 64 then some (match d with
    | .left => ((x <<< k) % 2^64) % 2^w
    | .right => (x >>> k) % 2^w)
  else none

def evaluate (w : Nat) (x : Nat) (a b : BitVec 32) : List Step → Option Nat
  | [] => some x
  | s :: ss => do
    let next ← shift w x (readArg a b s.arg &&& s.mask) s.direction
    evaluate w next a b ss

inductive Outcome where | scalar | invalidCShift | store (v : Nat) deriving DecidableEq

def run (p : Plan) (x : BitVec w) (a b : BitVec 32) : Outcome :=
  if p.bounds.all (fun bound => decide (readArg a b bound.1 < bound.2)) then
    ((evaluate w x.toNat a b p.steps).map Outcome.store).getD .invalidCShift
  else .scalar

def source (x : BitVec w) (a b : BitVec 32) : Outcome :=
  if a.toNat < w ∧ b.toNat < w then .store ((((x >>> a.toNat) <<< b.toNat) >>> a.toNat).toNat)
  else .scalar

def expected (w : Nat) : Plan :=
  ⟨[(.first,w),(.second,w)],
   [⟨.right,.first,w-1⟩, ⟨.left,.second,w-1⟩, ⟨.right,.first,w-1⟩]⟩

private theorem unmask (k e : Nat) (bound : k < 2^e) : k &&& (2^e-1) = k := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt bound]

theorem right_defined (x : BitVec w) (k : Nat) (ok : k < w) (width : w ≤ 64) :
    shift w x.toNat k .right = some (x >>> k).toNat := by
  have valid := Nat.lt_of_lt_of_le ok width
  simp [shift,valid,BitVec.toNat_ushiftRight,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) x.isLt)]

-- Wrapping left shift acts on a word's bits for either signedness.
theorem left_defined (x : BitVec w) (k : Nat) (ok : k < w) (width : w ≤ 64) :
    shift w x.toNat k .left = some (x <<< k).toNat := by
  have valid := Nat.lt_of_lt_of_le ok width
  simp [shift,valid,BitVec.toNat_shiftLeft,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 width)]

theorem emitted_agrees (p : Plan) (e : Nat) (width : 2^e ≤ 64) (shape : p = expected (2^e))
    (x : BitVec (2^e)) (a b : BitVec 32) : run p x a b = source x a b := by
  subst p
  by_cases ha : a.toNat < 2^e <;> by_cases hb : b.toNat < 2^e
  · have aMask := unmask _ _ ha
    have bMask := unmask _ _ hb
    simp only [run, source, expected, List.all_cons, List.all_nil, readArg, ha, hb, decide_true,
      Bool.and_self, if_true, evaluate, aMask, bMask, right_defined x _ ha width,
      left_defined (x >>> a.toNat) _ hb width,
      right_defined ((x >>> a.toNat) <<< b.toNat) _ ha width, bind, Option.bind,
      Option.map_some, Option.getD_some, and_self]
  all_goals simp [run,source,expected,readArg,ha,hb]

open Lean in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[``right_defined, ``left_defined, ``emitted_agrees] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do throwError "{name} uses unadmitted assumption {dependency}"

end Makoto.ParallelShiftGuard
