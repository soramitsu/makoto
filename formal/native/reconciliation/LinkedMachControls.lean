import LinkedMachProof

/-! Change raw file bytes inside the kernel after the archive identity
check. These cases exercise distinct structural and instruction checks. -/
namespace NiuePay.Mach.Controls
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def edit (offset : Nat) : Reader := fun p =>
  if p = offset then image p ^^^ 1 else image p

theorem architecture : header (edit 4) = false := by rfl
theorem permissions : mapping (edit 164) length = false := by rfl
theorem relocations : mapping (edit 1812) length = false := by rfl
theorem symbolValue : symbols (edit (412600 + 2951*16 + 8)) = false := by rfl
theorem startDelta : starts (edit 411704) = false := by rfl

-- Redirect the first rebase into the text segment rather than segment 2.
theorem rebaseText : fixups (fun p => if p = 409601 then 0x21 else image p) = false := by rfl
theorem lazyText : lazyBinds (fun p => if p = 409840 then 0x71 else image p)
    72 409840 = false := by rfl

theorem callerTarget : links (edit (first + 19*4)) = false := by rfl
theorem adapterTarget : links (edit (adapter + 71*4)) = false := by rfl
theorem instruction :
    (words (edit batch) batch 989 == batchWords) = false := by rfl

#print axioms architecture
#print axioms permissions
#print axioms relocations
#print axioms symbolValue
#print axioms startDelta
#print axioms rebaseText
#print axioms lazyText
#print axioms callerTarget
#print axioms adapterTarget
#print axioms instruction
end NiuePay.Mach.Controls
