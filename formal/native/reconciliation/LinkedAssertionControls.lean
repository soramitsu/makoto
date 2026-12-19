import LinkedAssertion

namespace NiuePay.A64.Residual.Assertion.Controls
open NiuePay.Batch
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def flip (pc bit : Nat) := Mach.closureWords.set pc
  ((Mach.closureWords[pc]?.getD 0) ^^^ (1 <<< bit))

def edits : List (Nat × Nat × Nat) :=
  [(0,20,0), (0,21,0), (0,22,12), (0,23,12), (0,24,16),
   (0,25,5), (0,26,0), (0,27,5), (0,14,5), (15,254,5)]

theorem checks :
    edits.all (fun (i, pc, bit) =>
      decide (decode (flip pc bit) i ≠ some (checked i))) = true := by decide

def pointers (words : List Nat) :=
  (target words 0x2000 0 278).map fun e => (e.x0, e.x1, e.pc, e.lr)

theorem control :
    pointers Mach.closureWords = some (0x1fc0,0x1fd0,0x100045b78,0x1000034e4) := by rfl

theorem mutations :
    [278,279,280].all (fun pc => (List.range 32).all (fun bit =>
      pointers (flip pc bit) != pointers Mach.closureWords)) = true := by decide

#print axioms checks
#print axioms control
#print axioms mutations
end NiuePay.A64.Residual.Assertion.Controls
