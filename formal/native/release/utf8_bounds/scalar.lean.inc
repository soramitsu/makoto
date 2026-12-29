import Lean
import Utf8ScalarRows0
import Utf8ScalarRows1
import Utf8ScalarRows2
import Utf8ScalarRows3
import Utf8ScalarRows4
import Utf8ScalarRows5
import Utf8ScalarRows6
import Utf8ScalarRows7
namespace Norito.Release.Utf8Scalar
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem allChecked : (List.range ranks.size).all (checkRow code ranks) = true := by
  have represented : List.range ranks.size = @0@ := by decide +kernel
  rw [represented]
  simp only [List.all_cons, List.all_nil, @1@, Bool.and_self]
theorem admitted : ∀ s, 0 < height ranks s → checkOne code ranks s = true := all_rows allChecked
def scalarCosts : List Nat := @2@
theorem scalarRoots : (List.range 16).all (fun n => decide (n < 1) ||
    (0 < height ranks (pack 84 n 0 0) && height ranks (pack 84 n 0 0) == (scalarCosts[n]?.getD 0) &&
      height ranks (pack 84 n 0 0) ≤ @3@*n+@4@ && height ranks (pack 84 n 0 0) ≤ @5@)) = true := by decide +kernel
theorem scalarTerminates (remaining : Nat) (nlo : 1 ≤ remaining) (nhi : remaining ≤ 15)
    (select : Nat → Bool) :
    ∃ steps ending, Runs code select (pack 84 remaining 0 0) steps ending ∧
      steps ≤ scalarCosts[remaining]?.getD 0 ∧ steps ≤ @3@*remaining+@4@ ∧ steps ≤ @5@ ∧ ending ≠ .empty := by
  have root := List.all_eq_true.mp scalarRoots remaining (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at root
  rcases root with h | h
  · omega
  · obtain ⟨steps,ending,run,lim,location⟩ := certificate_sound admitted h.1.1.1 select
    exact ⟨steps,ending,run,by omega,by omega,by omega,location (by unfold pack; omega)⟩
def dispatchCosts : List Nat := @6@
theorem dispatchRoots : (List.range 16).all (fun n => decide (n < 0) ||
    (0 < height ranks (pack 0 n 0 0) && height ranks (pack 0 n 0 0) == (dispatchCosts[n]?.getD 0) &&
      height ranks (pack 0 n 0 0) ≤ @7@*n+@8@ && height ranks (pack 0 n 0 0) ≤ @9@)) = true := by decide +kernel
theorem dispatchTerminates (remaining : Nat) (nlo : 0 ≤ remaining) (nhi : remaining ≤ 15)
    (select : Nat → Bool) :
    ∃ steps ending, Runs code select (pack 0 remaining 0 0) steps ending ∧
      steps ≤ dispatchCosts[remaining]?.getD 0 ∧ steps ≤ @7@*remaining+@8@ ∧ steps ≤ @9@ := by
  have root := List.all_eq_true.mp dispatchRoots remaining (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at root
  rcases root with h | h
  · omega
  · obtain ⟨steps,ending,run,lim,location⟩ := certificate_sound admitted h.1.1.1 select
    exact ⟨steps,ending,run,by omega,by omega,by omega⟩
def returnPC : End → Nat | .empty => @10@ | .success => @11@ | .reject => @12@
theorem returnedInstruction (ending : End) : code[(returnPC ending-@13@)/4]?.getD 0 = 0xd65f03c0 := by
  cases ending <;> decide +kernel
theorem emptyDispatch (select : Nat → Bool) : Runs code select (pack 0 0 0 0) 5 .empty := by
  apply Runs.move (c:=1) (a:=pack 4 0 0 0) (b:=pack 4 0 0 0) (dt:=4) (by decide +kernel)
  simp only [ite_self]
  apply Runs.move (c:=1) (a:=pack 5 0 0 0) (b:=pack 5 0 0 0) (dt:=3) (by decide +kernel)
  simp only [ite_self]
  apply Runs.move (c:=1) (a:=pack 6 0 0 0) (b:=pack 6 0 0 0) (dt:=2) (by decide +kernel)
  simp only [ite_self]
  apply Runs.move (c:=1) (a:=pack 7 0 0 0) (b:=pack 7 0 0 0) (dt:=1) (by decide +kernel)
  simp only [ite_self]
  exact Runs.stop (by decide +kernel)
def mutant := code.set! 123 @14@
theorem mutantSelf : project mutant @15@ = .go 1 @16@ @15@ := by decide +kernel
def followFalse (raw : Array Nat) (s : Nat) : Nat → Nat
  | 0 => s
  | n+1 => match project raw s with | .go _ _ b => followFalse raw b n | _ => s
theorem mutantLoops (n : Nat) : followFalse mutant @15@ n = @15@ := by
  induction n with | zero => rfl | succ n ih => simpa only [followFalse,mutantSelf] using ih
end Norito.Release.Utf8Scalar
run_cmd do
  for entry in [`Norito.Release.Utf8Scalar.scalarTerminates, `Norito.Release.Utf8Scalar.dispatchTerminates,
      `Norito.Release.Utf8Scalar.emptyDispatch, `Norito.Release.Utf8Scalar.mutantLoops] do
    for ax in ← Lean.collectAxioms entry do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax} in {entry}"
