import Lean
namespace Norito.Release.HeaderContract
abbrev Byte := BitVec 8
abbrev Word := BitVec 64
abbrev Reply := BitVec 256

def pack (tag layout size crc : (BitVec 64)) : (BitVec 256) := tag ++ layout ++ size ++ crc

def word (w : Nat → (BitVec 8)) (offset : Nat) : Nat → (BitVec 64)
  | 0 => 0
  | n+1 => word w offset n ||| ((w (offset+n)).setWidth 64 <<< (n*8))

def tagLayout (w : Nat → (BitVec 8)) : (BitVec 64) :=
  if w 5 = 1 then 2 else if w 39 = 2 then 1 else 0

def valid (w s : Nat → (BitVec 8)) (cap slen maximum : (BitVec 64)) : Bool :=
  40 ≤ cap && slen == 16 && w 0 == 78 && w 1 == 82 && w 2 == 84 && w 3 == 48 &&
  w 4 == 0 && w 22 == 0 && ((w 5 == 0 && (w 39 == 0 || w 39 == 2)) || (w 5 == 1 && w 39 == 0)) &&
  (List.range 16).all (fun i => w (6+i) == s i) && word w 23 8 ≤ maximum

def wireReply (w s : Nat → (BitVec 8)) (cap slen maximum : (BitVec 64)) : (BitVec 256) :=
  if valid w s cap slen maximum then pack 1 (tagLayout w) (word w 23 8) (word w 31 8) else pack 0 0 0 0
end Norito.Release.HeaderContract
