import LinkedMachFixups
import LinkedMachImage

namespace NiuePay.Mach
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def image : Reader := unpack pages

theorem formatOK : header image = true := by rfl
theorem mapped : mapping image length = true := by rfl
theorem names : symbols image = true := by rfl
theorem boundaries : starts image = true := by rfl
theorem patches : fixups image = true := by rfl
theorem direct : links image = true := by rfl
theorem closureCode : words image first 281 = closureWords := by rfl
theorem adapterCode : words image adapter 77 = adapterWords := by rfl
theorem batchCode : words image batch 989 = batchWords := by rfl

theorem batchWord (i : Nat) (hi : i < 989) :
    batchWords[i]? = some (u32 image (batch + 4*i)) := by
  rw [← batchCode, words, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- All three expected instruction lists are read from the same image.
Selected nlist entries and decoded function extents agree with each
direct branch, including the separate assertion-failure destination. -/
theorem binding :
    header image = true ∧ mapping image length = true ∧
    symbols image = true ∧ starts image = true ∧ fixups image = true ∧
    links image = true ∧ words image first 281 = closureWords ∧
    words image adapter 77 = adapterWords ∧ words image batch 989 = batchWords :=
  ⟨formatOK, mapped, names, boundaries, patches, direct, closureCode, adapterCode, batchCode⟩

#print axioms formatOK
#print axioms mapped
#print axioms names
#print axioms boundaries
#print axioms patches
#print axioms direct
#print axioms closureCode
#print axioms adapterCode
#print axioms batchCode
#print axioms batchWord
#print axioms binding
end NiuePay.Mach
