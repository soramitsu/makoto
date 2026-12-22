import LoanLoopsReceiptClaims27
import LoanLoopsReceiptClaims29

/-! Extract arithmetic only through the table of authenticated positions.
The grouped release has two additional goals for an inconsistent path.
Its live rules skip those two positions. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000


theorem takeProof {t : Index} {items : List Claim} (all : Recorded t items)
    (size : t.manifest.rows.length = items.length)
    (i : Nat) (bound : i < items.length) : items[i].proposition := by
  obtain ⟨_,a,_,atIndex,_,proved,_⟩ := all.2 i (size.symm ▸ bound)
  have eq := (List.getElem?_eq_some_iff.mp atIndex).choose_spec
  exact eq.symm ▸ proved

theorem live27 {t : Index} (all : Recorded t (borrower27 ++ scalar27))
    (size : t.manifest.rows.length = 27) : NestedReceipt.suffix := by
  have atGoal := takeProof all (size.trans count27.symm)
  exact ⟨atGoal 16 (by decide +kernel),atGoal 17 (by decide +kernel),atGoal 18 (by decide +kernel),
    atGoal 19 (by decide +kernel),atGoal 20 (by decide +kernel),atGoal 21 (by decide +kernel),
    atGoal 22 (by decide +kernel),atGoal 23 (by decide +kernel),atGoal 24 (by decide +kernel),
    atGoal 25 (by decide +kernel),atGoal 26 (by decide +kernel)⟩

theorem live29 {t : Index} (all : Recorded t (borrower29 ++ scalar29))
    (size : t.manifest.rows.length = 29) : Release.Live := by
  have atGoal := takeProof all (size.trans count29.symm)
  exact ⟨atGoal 16 (by decide +kernel),atGoal 17 (by decide +kernel),atGoal 18 (by decide +kernel),
    atGoal 19 (by decide +kernel),atGoal 20 (by decide +kernel),atGoal 21 (by decide +kernel),
    atGoal 24 (by decide +kernel),atGoal 25 (by decide +kernel),atGoal 26 (by decide +kernel),
    atGoal 27 (by decide +kernel),atGoal 28 (by decide +kernel)⟩

def Runs (p : Schema.Program) (a : Recognize.Shape) :=
  ∀ n : Nat, n ≤ 255 → ∀ r : Steps.Input,
    Frames.Complete p 9 a.fuel a.term a.count (argument n r.value) (Infer.Outcome p n r)

variable {p : Schema.Program} {a : Recognize.Shape} {t : Index}

theorem viaTable (accepted : Recognize.recognize p = some a) (rules : Rules) :
    Runs p a := by
  obtain ⟨_,link,_,test⟩ := (Recognize.recognize_iff p a).mp accepted
  have checks := Infer.exact_test.mp test
  intro n fit r
  have full := Frames.family link checks.slots checks.room checks.code rules fit r
  apply Frames.scope checks.slots checks.code
  apply Frames.strengthen (o := Traced.Order.plain) full.full
  have good := arbitrary_body link
    (valid checks.slots checks.room checks.code rules fit r) rfl Traced.Order.plain
  obtain ⟨code,v,t,i,body,h,result⟩ := good
  refine ⟨code,v,t,i,body,⟨h,_,_,checks.count,?_,?_⟩,result⟩
  · simp [Satisfied]
  · simp [Satisfied,countClaim,CoreVC.eval,Bridge.compute,scalarState,Contracts.number,h.1,
      Value.num,argument,bindArray,setSlot]

theorem replay27 (accepted : Recognize.recognize p = some a)
    (all : Recorded t (borrower27 ++ scalar27)) (size : t.manifest.rows.length = 27) : Runs p a :=
  viaTable accepted (Canonical.previous (live27 all size))

theorem replay29 (accepted : Recognize.recognize p = some a)
    (all : Recorded t (borrower29 ++ scalar29)) (size : t.manifest.rows.length = 29) : Runs p a :=
  viaTable accepted (Release.rules (live29 all size))

#print axioms takeProof
#print axioms live27
#print axioms live29
#print axioms viaTable
#print axioms replay27
#print axioms replay29
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
