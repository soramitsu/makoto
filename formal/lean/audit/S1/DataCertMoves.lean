import DataCertSteps

/-! The remaining goals, as in `DataCertCalls`. -/
namespace Makoto.S1.Raw.Full.Goal.Cert.Steps
open NativeProof
set_option autoImplicit false
set_option maxRecDepth 65536
set_option linter.unusedSectionVars false

variable [Meaning]

theorem call6_0 : MixedReceipt.invoke checker 16384 matrix6_0 [2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0] = true := by decide +kernel
theorem good6 : item6.Good checker :=
  ⟨by decide +kernel,by decide +kernel,by decide,rfl,List.forall_mem_cons.mpr ⟨call6_0,nofun⟩⟩

theorem call7_0 : MixedReceipt.invoke checker 16384 matrix7_0 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1] = true := by decide +kernel
theorem call7_1 : MixedReceipt.invoke checker 16384 matrix7_1 [0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2,0,0,1] = true := by decide +kernel
theorem good7 : item7.Good checker :=
  ⟨by decide +kernel,by decide +kernel,by decide,rfl,List.forall_mem_cons.mpr ⟨call7_0,List.forall_mem_cons.mpr ⟨call7_1,nofun⟩⟩⟩

theorem call8_0 : MixedReceipt.invoke checker 16384 matrix8_0 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1] = true := by decide +kernel
theorem call8_1 : MixedReceipt.invoke checker 16384 matrix8_1 [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1] = true := by decide +kernel
theorem good8 : item8.Good checker :=
  ⟨by decide +kernel,by decide +kernel,by decide,rfl,List.forall_mem_cons.mpr ⟨call8_0,List.forall_mem_cons.mpr ⟨call8_1,nofun⟩⟩⟩

theorem call9_0 : MixedReceipt.invoke checker 16384 matrix9_0 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2,1] = true := by decide +kernel
theorem call9_1 : MixedReceipt.invoke checker 16384 matrix9_1 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,1] = true := by decide +kernel
theorem good9 : item9.Good checker :=
  ⟨by decide +kernel,by decide +kernel,by decide,rfl,List.forall_mem_cons.mpr ⟨call9_0,List.forall_mem_cons.mpr ⟨call9_1,nofun⟩⟩⟩

end Makoto.S1.Raw.Full.Goal.Cert.Steps
