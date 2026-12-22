import LoanSummaryIndex0
import LoanSummaryIndex1
import LoanSummaryIndex2
import LoanSummaryIndex3
import LoanSummaryIndex4
import LoanSummaryIndex5

/-! Each archive is named explicitly. The converse uses the original
quantified write obligation, so even an alternative receipt cannot
establish these conditions outside the six-element array. -/
namespace Makoto.S1.Loans.Nested.Borrow.Summary
open NativeProof EvidenceReplay Windows Sequence Sequence.Demo Sequence.Certificates
open Example
set_option autoImplicit false
set_option maxHeartbeats 5000000

structure Source where
  raw : CoreBytes.Bytes
  program : Schema.Program
  keys : Bundle Expected
  files : Bundle Bytes
  pack : Lengths.Merged.Batch

def catalog : Nat → Option Source
  | 0 => some ⟨Index0.raw,Source0.program,Index0.identities,Index0.files,Source0.tickets⟩
  | 1 => some ⟨Index1.raw,Source1.program,Index1.identities,Index1.files,Source1.tickets⟩
  | 2 => some ⟨Index2.raw,Source2.program,Index2.identities,Index2.files,Source2.tickets⟩
  | 3 => some ⟨Index3.raw,Source3.program,Index3.identities,Index3.files,Source3.tickets⟩
  | 4 => some ⟨Index4.raw,Source4.program,Index4.identities,Index4.files,Source4.tickets⟩
  | 5 => some ⟨Index5.raw,Source5.program,Index5.identities,Index5.files,Source5.tickets⟩
  | _ => none

def Source.complete (s : Source) (k : Nat) :=
  Summary.Release .single k s.raw s.program s.keys s.files s.pack

theorem recorded {k : Nat} {s : Source} (entry : catalog k = some s) :
    s.complete k := by
  match k with
  | 0 => cases entry; exact Source0.verified
  | 1 => cases entry; exact Source1.verified
  | 2 => cases entry; exact Source2.verified
  | 3 => cases entry; exact Source3.verified
  | 4 => cases entry; exact Source4.verified
  | 5 => cases entry; exact Source5.verified
  | _+6 => contradiction

theorem necessary {k : Nat} {s : Source} (proof : s.complete k) : k < 6 :=
  Lengths.Use.necessary (Sequence.Certificates.checked proof.receipts)

theorem family (k : Nat) :
    k < 6 ↔ ∃ s, catalog k = some s ∧ s.complete k := by
  constructor
  · intro small
    have inRange : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases inRange with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl,recorded rfl⟩
  · rintro ⟨s,_,proof⟩
    exact necessary proof

theorem output {k : Nat} (small : k < 6) (x y u v : Fixture.Row) :
    ∃ s t, catalog k = some s ∧ s.complete k ∧
      Result (effects k) (atIndex k) 8 (header (dispatcher 0)) (outerInput x y u v) t ∧
      t 0 = some (.array [payload x y,answer k y u v]) := by
  obtain ⟨s,entry,verified⟩ := (family k).mp small
  obtain ⟨t,res,eq⟩ := verified.output x y u v
  exact ⟨s,t,entry,verified,res,eq⟩

end Makoto.S1.Loans.Nested.Borrow.Summary
