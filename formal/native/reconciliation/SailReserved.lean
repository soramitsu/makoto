import SailFields
namespace NiuePay.SailReserved
open SailFields
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
def source : List Clause :=
  [⟨1017,0xffff0000,0x0,[(0, 16)]⟩]
def compiled : List Clause :=
  [⟨1017,0xffff0000,0x0,[(48, 0)]⟩]
theorem checked : agrees source compiled = true := by decide +kernel
theorem arguments (word see : Nat) (allow : Nat → Bool) :
    dispatch extract compiled word see allow = dispatch slice source word see allow :=
  translated checked word see allow
#print axioms checked
#print axioms arguments
end NiuePay.SailReserved
