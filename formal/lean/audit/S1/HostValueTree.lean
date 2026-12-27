import HostFlowOrdinary

/-! Cost of a loop-free body with conditional branches. Entering a
    branch suspends its enclosing block. Falling off the end costs one
    administrative step, whereas returning discards all pending blocks. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw
set_option autoImplicit false

def valueTree : Block → Bool
  | [] => true
  | ⟨.Return _,_,_⟩::xs => xs.isEmpty
  | ⟨.If _ yes no,_,_⟩::xs => valueTree yes && valueTree no && valueTree xs
  | ⟨k,_,_⟩::xs => localOp k && valueTree xs

def treeCost : Block → Nat → Nat
  | [],after => after
  | ⟨.Return _,_,_⟩::_,_ => 1
  | ⟨.If _ yes no,_,_⟩::xs,after =>
    let tail := treeCost xs after + 1
    max (treeCost yes tail) (treeCost no tail) + 1
  | _::xs,after => treeCost xs after + 1

def valueCost (code : Block) : Nat := treeCost code 2

end Makoto.S1.HostLive.StaticFlow.Sequence
