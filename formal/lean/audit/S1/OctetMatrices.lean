import OctetItems

/-! The six calls to the embedded matrix checker. -/
namespace Makoto.S1.Raw.Full.Goal.Cert.Octet
open NativeProof
open Steps (checker)
set_option autoImplicit false
set_option maxRecDepth 65536


theorem call0_0 : MixedReceipt.invoke checker 16384 matrix0_0 [0,0,1,0,1,0,0,0,0,0,1] = true := by decide +kernel
theorem call0_1 : MixedReceipt.invoke checker 16384 matrix0_1 [0,1,0,0,0,1,0,0,0,0,0,1] = true := by decide +kernel
theorem good0 : item0.Good checker :=
  ⟨by decide +kernel,by decide +kernel,by decide,rfl,List.forall_mem_cons.mpr ⟨call0_0,List.forall_mem_cons.mpr ⟨call0_1,nofun⟩⟩⟩

theorem call1_0 : MixedReceipt.invoke checker 16384 matrix1_0 [0,1,0,0,0,0,0,0,0,0,0,1] = true := by decide +kernel
theorem call1_1 : MixedReceipt.invoke checker 16384 matrix1_1 [0,0,0,0,1,0,0,1,0,0,0,1] = true := by decide +kernel
theorem call1_2 : MixedReceipt.invoke checker 16384 matrix1_2 [0,1,0,0,0,0,0,0,0,0,0,0,1] = true := by decide +kernel
theorem call1_3 : MixedReceipt.invoke checker 16384 matrix1_3 [0,0,0,0,0,1,0,1,0,0,0,1,0] = true := by decide +kernel
/-- A hint may stop expansion only at a prefix. Each resulting matrix still
    has to pass the ordinary matrix checker on the weights in the file. These
    are the stops for the second postcondition on this release. -/
def stops : Scheduler.Hints :=
  ⟨fun ms => ms.getLast?.any fun (r,_) => r 0 == 255 && r 1 == -1,
    fun i _ => i == 3 || i == 5,fun _ => false⟩

theorem rows1 :
    ((quickRows item1.question 32 stops 512).bind fun y => MixedReceipt.pack y.1 y.2) = some item1.matrices := by
  decide +kernel

theorem calls1 : ∀ y ∈ item1.matrices.zip item1.weights, MixedReceipt.invoke checker 16384 y.1 y.2 = true :=
  List.forall_mem_cons.mpr ⟨call1_0,List.forall_mem_cons.mpr ⟨call1_1,
    List.forall_mem_cons.mpr ⟨call1_2,List.forall_mem_cons.mpr ⟨call1_3,nofun⟩⟩⟩⟩

#print axioms rows1
#print axioms calls1
end Makoto.S1.Raw.Full.Goal.Cert.Octet
