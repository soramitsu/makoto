import HostMixedReceiptOperands

/-! An eager list of interval updates for the existing product checker.
    Each update computes the amended range once. Its view as a function
    is exactly the interval store used by ProductBounds, including the
    source order of the comparisons and both sides of an equation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Operands

open NativeProof IntervalArithmetic
open NativeProof.RawGround (Raw)
open Raw.Full.Goal.Cert
namespace Saved

abbrev Table := List (Nat × Interval)

def view : Table → IntervalArithmetic.Store
  | [], _ => unknown
  | (k,v)::tail, i => if k = i then v else view tail i

def refine (s : Table) (i : Nat) (v : Interval) : Table :=
  (i,intersection (view s i) v) :: s

theorem refined (s : Table) (i : Nat) (v : Interval) :
    view (refine s i v) = updateAt (view s) i v := by
  funext k
  by_cases e : k = i
  · simp [refine,view,updateAt,e]
  simp [refine,view,updateAt,e,Ne.symm e]

def narrow (s : Table) (a : IntervalArithmetic.Scalar) (v : Interval) : Table :=
  match a with
  | .atom i => refine s i v
  | _ => s

theorem narrowed (s : Table) (a : IntervalArithmetic.Scalar) (v : Interval) :
    view (narrow s a v) = Bounds.Product.narrow (view s) a v := by
  cases a <;> first | rfl | exact refined _ _ _

def pair (s : Table) (fuel : Nat) (a b : IntervalArithmetic.Scalar) (eq : Bool) : Table :=
  let l := amendLeft (Bounds.Product.rangeOf (view s) fuel b) 0 eq
  let r := amendRight (Bounds.Product.rangeOf (view s) fuel a) 0 eq
  narrow (narrow s a l) b r

theorem paired (s : Table) (fuel : Nat) (a b : IntervalArithmetic.Scalar) (eq : Bool) :
    view (pair s fuel a b eq) = Bounds.Product.refinePair (view s) fuel a b eq := by
  simp only [pair,Bounds.Product.refinePair,narrowed]

def learn (names : RawBounds.Names) (fuel : Nat) (s : Table) : Raw → Table
  | .infixOp op a b =>
    match RawBounds.parse names fuel a, RawBounds.parse names fuel b with
    | some x, some y =>
      match op with
      | .eq => pair s fuel x.scalar y.scalar true
      | .le => pair s fuel x.scalar y.scalar false
      | _ => s
    | _, _ => s
  | _ => s

theorem learned (names : RawBounds.Names) (fuel : Nat) (s : Table) (r : Raw) :
    view (learn names fuel s r) = Bounds.Product.learn names fuel (view s) r := by
  cases r <;> try rfl
  case infixOp op a b =>
    simp only [learn,Bounds.Product.learn]
    cases RawBounds.parse names fuel a <;> cases RawBounds.parse names fuel b <;>
      cases op <;> first | rfl | exact paired _ _ _ _ _

theorem scanned (names : RawBounds.Names) (fuel : Nat) (s : Table) (rs : List Raw) :
    view (rs.foldl (learn names fuel) s) = rs.foldl (Bounds.Product.learn names fuel) (view s) := by
  induction rs generalizing s with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldl_cons,ih,learned]

def establish (q : Raw.Full.Goal.Cert.Question) (fuel : Nat) : Bool := Id.run do
  let some table := MixedDeclarations.initialize q.decls q.premises.length | return false
  let names := RawBounds.integers table
  let s := q.premises.foldl (learn names fuel) []
  return (Bounds.Product.formula names (view s) fuel q.claim).isSome

theorem identical (q : Raw.Full.Goal.Cert.Question) (fuel : Nat) :
    establish q fuel = Bounds.Product.establish q fuel := by
  cases hit : MixedDeclarations.initialize q.decls q.premises.length with
  | none => simp [establish,Bounds.Product.establish,hit]
  | some table =>
    simp only [establish,Bounds.Product.establish,hit]
    rw [scanned]
    rfl

end Saved

end Receipts.Operands

#print axioms Receipts.Operands.Saved.refined
#print axioms Receipts.Operands.Saved.narrowed
#print axioms Receipts.Operands.Saved.paired
#print axioms Receipts.Operands.Saved.learned
#print axioms Receipts.Operands.Saved.scanned
#print axioms Receipts.Operands.Saved.identical
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
