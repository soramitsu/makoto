import Makoto.V2

/-! Ukehi emits the rules-2 vector carrier in the Makoto.V2 namespace.
The default audit also checks the capacity projection on this carrier. -/
namespace NativeProof.ServiceVector

theorem empty_capacity (α : Type) :
    Makoto.V2.cap (default : Makoto.V2.Vec α) = 0 := rfl

end NativeProof.ServiceVector
