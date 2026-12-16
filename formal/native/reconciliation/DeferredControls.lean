import DeferredFrame

/-!
Execution controls for the linked body. Each edit replaces one complete
encoded word. The replacement goes through the same decoder as the
unmodified image. A failure of the model (none) is distinguished from
an ordinary return with the wrong count, status, or limb.
-/
namespace NiuePay.A64.Deferred.Controls
open NiuePay.Batch
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def replaceWord (pc word : Nat) : Program :=
  fun j => if j == pc then decode j word else code j

-- Reduce unchanged instructions with the already checked LLVM equality.
private theorem view (pc word : Nat) :
    replaceWord pc word = fun j => if j == pc then decode j word else llvm[j]? := by
  funext j
  rw [replaceWord, codeEq]

private def batch (n : Word) : Lengths := ⟨n,n,n,n,n,n,n,n⟩
private def start : Totals := ⟨0,0,top,0,0,0,0,0,0,0,0,0⟩
private def charge : Row := ⟨0,1,1,0,0,0,0,4⟩
private def credited : Totals := ⟨1,1,0,0,1,0,0,0,0,0,0,0⟩
private def full : Totals := {start with sh := top}
private def mismatch : Lengths := {(batch 1) with scheduled := 0}

private def success (p : Program) := fastPath p (batch 1) start start 0 charge

-- Continue with the actual negative counter from the back edge. Rebuilding
-- it from the index would conceal an incorrect decrement in the first row.
private def refusal (p : Program) : Option Stop := do
  let n := batch 2
  let .fast i d o neg ← fastPath p n start start 0 charge | none
  run p n (some {charge with f := 0}) 128 76 (atHead true o d i neg)

private def overflow (p : Program) := slowPath p (batch 1) full 0 charge
private def shape (p : Program) := enter p mismatch start

theorem originals :
    success code = some (.done ⟨credited, 1, 0⟩) ∧
    refusal code = some (.done ⟨credited, 1, 2⟩) ∧
    overflow code = some (.done ⟨full, 0, 5⟩) ∧
    shape code = some (.done ⟨start, 0, 7⟩) ∧
    enter code (batch 1) start = some (.fast 0 start (reserve start) 0) := by
  rw [show code = fun j => llvm[j]? from funext codeEq]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- SUB #0 leaves the accepted index intact but loses the maintenance count
on the following refusal. -/
theorem counterEdit :
    decode 123 0xd10001ef = some (.subImm 15 15 0) ∧
    refusal (replaceWord 123 0xd10001ef) = some (.done ⟨{credited with m := 0}, 1, 2⟩) := by
  rw [view]
  exact ⟨rfl, rfl⟩

/-- Replacing ADC with ADD independently loses the scheduled carry in each
of the two publication blocks. -/
theorem successCarryEdit :
    decode 233 0x8b0b01eb = some (.add 11 15 11) ∧
    success (replaceWord 233 0x8b0b01eb) = some (.done ⟨{credited with sh := 0}, 1, 0⟩) := by
  rw [view]
  exact ⟨rfl, rfl⟩

theorem refusalCarryEdit :
    decode 330 0x8b100230 = some (.add 16 17 16) ∧
    refusal (replaceWord 330 0x8b100230) = some (.done ⟨{credited with sh := 0}, 1, 2⟩) := by
  rw [view]
  exact ⟨rfl, rfl⟩

/-- Testing the collected carry twice misses the scheduled overflow. -/
theorem checkedOverflowEdit :
    decode 168 0x3700113b = some (.tbnz 27 0 305) ∧
    overflow (replaceWord 168 0x3700113b) = some (.done ⟨{credited with sh := 0}, 1, 0⟩) := by
  rw [view]
  exact ⟨rfl, rfl⟩

/-- Reading waived instead of collected turns a valid charge into a
conservation failure. -/
theorem columnEdit :
    decode 79 0xf8687af0 = some (.indexed false 16 23 8) ∧
    success (replaceWord 79 0xf8687af0) = some (.done ⟨start, 0, 1⟩) := by
  rw [view]
  exact ⟨rfl, rfl⟩

/-- Re-reading kind length in place of scheduled length admits a bad
descriptor set to the fast loop. -/
theorem descriptorEdit :
    decode 13 0xf940052a = some (.ldr 10 9 8) ∧
    shape (replaceWord 13 0xf940052a) = some (.fast 0 start (reserve start) 0) := by
  rw [view]
  exact ⟨rfl, rfl⟩

theorem statusEdit :
    decode 10 0x528000c1 = some (.imm true 1 6) ∧
    shape (replaceWord 10 0x528000c1) = some (.done ⟨start, 0, 6⟩) := by
  rw [view]
  exact ⟨rfl, rfl⟩

/-- LDP with swapped destinations decodes but the ABI check fails. -/
theorem restoreFault :
    decode 347 0xa94753f3 = some (.ldp 19 20 31 112) ∧
    success (replaceWord 347 0xa94753f3) = none := by
  rw [view]
  exact ⟨rfl, rfl⟩

/-- The incoming argument is at 144. Reading at 152 fails in CPU.load. -/
theorem stackFault :
    decode 31 0xf9404fea = some (.ldr 10 31 152) ∧
    enter (replaceWord 31 0xf9404fea) (batch 1) start = none := by
  rw [view]
  exact ⟨rfl, rfl⟩

theorem frameFault :
    decode 0 0xd10247ff = none ∧ enter (replaceWord 0 0xd10247ff) (batch 1) start = none := by
  rw [view]
  exact ⟨rfl, rfl⟩

#print axioms originals
#print axioms counterEdit
#print axioms successCarryEdit
#print axioms refusalCarryEdit
#print axioms checkedOverflowEdit
#print axioms columnEdit
#print axioms descriptorEdit
#print axioms statusEdit
#print axioms restoreFault
#print axioms stackFault
#print axioms frameFault
end NiuePay.A64.Deferred.Controls
