import CrcSpan
open Norito.Native.ReleaseCrc
namespace Candidate
def code := #[$words$]
theorem shape : decode code $entry$ = some $helper$ := by decide +kernel
theorem correct (base lo hi size : Nat) (ordered : lo ≤ hi) (bounded : hi ≤ size) :
    exec code $entry$ base lo hi size = some
      (if lo = hi then .returned 0 else .tail $helper$ 0 (base+lo) (hi-lo)) :=
  validSpan shape ordered bounded
end Candidate
