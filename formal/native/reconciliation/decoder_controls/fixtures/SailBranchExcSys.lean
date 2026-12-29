import SailFields
namespace NiuePay.SailBranchExcSys
open SailFields
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
def source : List Clause :=
  [⟨69,0xff000010,0x54000000,[(0, 4), (5, 19)]⟩,
   ⟨94,0xffffffff,0xd65f03c0,[]⟩]
def compiled : List Clause :=
  [⟨69,0xff000010,0x54000000,[(60, 0), (45, 5)]⟩,
   ⟨94,0xffffffff,0xd65f03c0,[]⟩]
theorem checked : agrees source compiled = true := by decide +kernel
theorem arguments (word see : Nat) (allow : Nat → Bool) :
    dispatch extract compiled word see allow = dispatch slice source word see allow :=
  translated checked word see allow
#print axioms checked
#print axioms arguments
end NiuePay.SailBranchExcSys
