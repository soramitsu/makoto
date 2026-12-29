namespace E@0@
def env : Env := ⟨#[@1@],#[@2@],#[@3@],#[@4@]⟩
def raw : Array Nat := #[@5@]
def atPC (p : Nat) : Option Norito.Release.ShaEntry.Event := do
  guard (@0@ ≤ p && p < @6@ && (p-@0@)%4 == 0)
  return .op (← Norito.Release.Bounds.decode env false @0@ @6@ p (← raw[(p-@0@)/4]?))
def Loans : Prop := @7@
theorem validLoans : Loans := @8@
def Child (p cost : Nat) : Prop := p = @1@ ∧ cost = @9@ ∧
  CompleteShaEntries.E@1@.raw = #[@10@] ∧ CompleteShaEntries.E@1@.Done p cost ∧ Loans
theorem childBound : Child @1@ @9@ :=
  ⟨rfl,rfl,by decide +kernel,CompleteShaEntries.E@1@.entryFinishes,validLoans⟩
abbrev Done := Finishes atPC Child (fun _ => False)
@11@theorem entryReturns : Done @0@ @12@ := p@0@
theorem badCall : Norito.Release.Bounds.decode env false @0@ @6@ @13@ 0x94000000 = none := by decide +kernel
end E@0@
#print axioms E@0@.entryReturns
