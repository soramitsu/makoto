import DataCertSteps

/-! The rows of the goals, and the calls of the checker. The kernel of Lean
    interprets the Core of the checker on each matrix. -/
namespace Makoto.S1.Raw.Full.Goal.Cert.Steps
open NativeProof
set_option autoImplicit false
set_option maxRecDepth 65536
set_option linter.unusedSectionVars false

variable [Meaning]

theorem call0_0 : MixedReceipt.invoke checker 16384 matrix0_0 [1] = true := by decide +kernel
theorem good0 : item0.Good checker :=
  ⟨by decide +kernel,by decide +kernel,by decide,rfl,List.forall_mem_cons.mpr ⟨call0_0,nofun⟩⟩

theorem call1_0 : MixedReceipt.invoke checker 16384 matrix1_0 [1,0,0,1,0,1,0,0,0,0,0,0,0] = true := by decide +kernel
theorem good1 : item1.Good checker :=
  ⟨by decide +kernel,by decide +kernel,by decide,rfl,List.forall_mem_cons.mpr ⟨call1_0,nofun⟩⟩

theorem call2_0 : MixedReceipt.invoke checker 16384 matrix2_0 [0,0,0,0,2,0,0,0,1,0,0,0,0,1] = true := by decide +kernel
theorem call2_1 : MixedReceipt.invoke checker 16384 matrix2_1 [0,0,0,0,0,0,0,1,0,0,0,2,0,0,1] = true := by decide +kernel
theorem good2 : item2.Good checker :=
  ⟨by decide +kernel,by decide +kernel,by decide,rfl,List.forall_mem_cons.mpr ⟨call2_0,List.forall_mem_cons.mpr ⟨call2_1,nofun⟩⟩⟩

theorem call3_0 : MixedReceipt.invoke checker 16384 matrix3_0 [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0] = true := by decide +kernel
theorem good3 : item3.Good checker :=
  ⟨by decide +kernel,by decide +kernel,by decide,rfl,List.forall_mem_cons.mpr ⟨call3_0,nofun⟩⟩

theorem call4_0 : MixedReceipt.invoke checker 16384 matrix4_0 [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0] = true := by decide +kernel
theorem good4 : item4.Good checker :=
  ⟨by decide +kernel,by decide +kernel,by decide,rfl,List.forall_mem_cons.mpr ⟨call4_0,nofun⟩⟩

theorem call5_0 : MixedReceipt.invoke checker 16384 matrix5_0 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0,2,0,0,0,2,0,0,0,0,0,1] = true := by decide +kernel
theorem call5_1 : MixedReceipt.invoke checker 16384 matrix5_1 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,0,2,0,0,0,2,0,0,0,0,0,1] = true := by decide +kernel
theorem good5 : item5.Good checker :=
  ⟨by decide +kernel,by decide +kernel,by decide,rfl,List.forall_mem_cons.mpr ⟨call5_0,List.forall_mem_cons.mpr ⟨call5_1,nofun⟩⟩⟩

end Makoto.S1.Raw.Full.Goal.Cert.Steps
