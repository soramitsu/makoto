import LoanCanonicalFrames

/-! Check the control tree and the procedure contracts separately.
The counter may have arbitrarily many nested tests. Its operational
verification uses an inferred invariant and rank. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
open Control Steps
open Contracts
open Lengths.SourceValues (Octet)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

namespace Infer

deriving instance DecidableEq for Loop.Op
deriving instance DecidableEq for Control.Tree
deriving instance DecidableEq for Structured.Layout
deriving instance DecidableEq for CoreVC.Expr
deriving instance DecidableEq for Contracts.LoopSpec
deriving instance DecidableEq for Contracts.Function

abbrev Clauses := List CoreVC.Expr × List CoreVC.Expr

def promises (p : Schema.Program) : Option Clauses := do
  let fn ← p.fns[9]?
  guard (fn.intrinsic.isNone && fn.effects.isEmpty && !fn.mayDiverge &&
    fn.traitContract.isNone && fn.decreases.isEmpty)
  return (← CoreVC.clauses fn false fn.requires, ← CoreVC.clauses fn true fn.ensures)

def accepts (p : Schema.Program) (f : Fragment) (fuel size : Nat) : Bool :=
  decide (layout p 9 = some (extent size) ∧ width f ≤ size ∧
    decode p 9 fuel = some (counter f) ∧ promises p = some ([],[countClaim]) ∧
    specification p 10 = some Contracts.helper)

structure Accepted (p : Schema.Program) (f : Fragment) (fuel size : Nat) : Prop where
  slots : layout p 9 = some (extent size)
  room : width f ≤ size
  code : decode p 9 fuel = some (counter f)
  count : promises p = some ([],[countClaim])
  step : specification p 10 = some Contracts.helper

variable {p : Schema.Program} {f : Fragment} {fuel size : Nat}

theorem exact_test : accepts p f fuel size = true ↔ Accepted p f fuel size := by
  unfold accepts
  rw [decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,
    fun h => ⟨h.slots,h.room,h.code,h.count,h.step⟩⟩

theorem initial {x : Int} (fit : Octet x) : Header x x 0 :=
  ⟨fit,fit,by unfold Word; decide,by omega⟩

theorem stopped {x k y : Int} (h : Header x k y) (off : decide (k > 0) = false) : y = x := by
  have := h.left.1
  have := h.inv
  simp at off
  omega

/-- The byte for the next rank comes from the actual invocation.
Derive its equation by evaluating the declared postcondition. -/
theorem effect (known : specification p 10 = some Contracts.helper) (safe : StepsSafe p) (s : Frame) (r : Steps.Input) (o : Choice) {k : Int}
    (fit : Octet k) (guarded : decide (k > 0) = true) :
    ∃ t z, invoke p o.val (retained s k r.value) .step = some t ∧
      Satisfied (argument k r.value) none Contracts.helper.pre ∧
      t 1 = some r.write.value ∧ Contracts.number (t 5) = some z ∧ z = k-1 ∧ Octet z := by
  have positive := of_decide_eq_true guarded
  obtain ⟨pre,t,run,⟨_,write⟩,spec,read,_,post⟩ := safe s r o k positive fit.2
  cases Option.some.inj (known.symm.trans read)
  have stated := post (.bin .eq .result (.bin .sub (.localVar 0) (.lit 1)))
    (by simp [Contracts.helper])
  cases seen : Contracts.number (t 5) with
  | none => simp [CoreVC.eval,seen] at stated
  | some z =>
    have eq : z = k-1 := by
      rw [seen] at stated
      simpa [CoreVC.eval,Bridge.compute,scalarState,argument,bindArray,setSlot,Value.num,
        Contracts.number] using stated
    refine ⟨t,z,run,pre,write,seen,eq,?_⟩
    have := fit.2
    unfold Octet
    omega

#print axioms exact_test
#print axioms effect
end Infer
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
