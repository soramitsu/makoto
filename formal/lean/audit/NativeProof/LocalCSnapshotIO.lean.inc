import LocalCRecordPrint

/-!
The two unformatted calls in the payload snapshot use stderr. The
character is narrowed exactly as for fputc. The string is bounded and
contains no interior nul. Both calls discard the library's return.
-/
namespace NativeProof.LocalCSnapshotIO
open LocalCFrame (Visible Memory)
open LocalCEvaluation (Inserts)
open LocalCRecord (Code Runs discard discardInserts paired text)

def char (audit : Bool) (c : Nat) : Code :=
  discard audit (.putc c) (some ((c : Int) % 256).toNat) none

def puts (audit : Bool) (s : String) : Code :=
  discard audit (.puts (text s)) (some 0) none

variable {v : Visible} {m : Memory}

theorem charInserts (c : Nat) : Inserts v (char false c) (char true c) :=
  discardInserts ..

theorem putsInserts (s : String) : Inserts v (puts false s) (puts true s) :=
  discardInserts ..

theorem charOK (c : Nat) : Runs m (char false c) (char true c) :=
  paired (.putc c)

theorem putsOK (s : String) (ok : ∀ b ∈ text s, 0 < b ∧ b < 256)
    (fits : (text s).length ≤ 4096) : Runs m (puts false s) (puts true s) :=
  paired (.puts 0 ok fits)

run_cmd do
  checkNativeProofAxioms ``charInserts
  checkNativeProofAxioms ``putsInserts
  checkNativeProofAxioms ``charOK
  checkNativeProofAxioms ``putsOK

end NativeProof.LocalCSnapshotIO
