import CrcLaneStep
namespace CrcLaneImage
open CrcLanes
def block : Nat → Option (Action × List Nat)
@0@  | _ => none
def copyEntry : Nat := @1@
def copyExit : Nat := @2@
def readEntry : Nat := @3@
def readExit : Nat := @4@
end CrcLaneImage
