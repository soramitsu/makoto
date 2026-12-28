import DataConst
import HostDispatch

/-! Runtime arguments of the host interface. A writable slice retains
    the local slot to which the host result must be returned. -/
namespace Makoto.S1.HostLive
open Schema
set_option autoImplicit false

inductive Actual where
  | scalar (t : IntTy) (z : Int)
  | shared (bytes : Host.Bytes)
  | buffer (slot : Nat) (bytes : Host.Bytes)
  deriving DecidableEq

def encode (bs : Host.Bytes) : Raw.Full.Value :=
  .node .array (bs.map fun b => Raw.Full.number b.val .U8)

def Actual.param : Actual → ParamMode × Schema.Ty
  | .scalar t _ => (.Value,.Int t)
  | .shared _ => (.Ref,.Slice (.Int .U8))
  | .buffer .. => (.RefMut,.Slice (.Int .U8))

def Actual.output : Actual → Option (Nat × Host.Bytes)
  | .buffer j bs => some (j,bs)
  | _ => none

end Makoto.S1.HostLive
