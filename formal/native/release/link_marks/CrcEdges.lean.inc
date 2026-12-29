import CrcCopySlotModel
namespace CrcEdges
open Norito.Release.LinkSlotMemory
open Norito.Native.Flow (bits)
set_option maxRecDepth 65536
structure Store where
  pc : Nat
  word : Nat
  root : Int
  index : Int
  off : Int
  width : Nat
  deriving DecidableEq
def checked (minimum : Nat) (s : Store) : Bool :=
  let addrOK := match decodeWrite s.word with
    | some (.immediate r k w) => r == bits s.word 5 5 && s.off == s.root+k && s.width == w
    | some (.indexed r i w) => r == bits s.word 5 5 && i == bits s.word 16 5 &&
      s.word &&& 0xffe0fc00 == 0xf8206800 && s.off == s.root+s.index && s.width == w
    | _ => false
  addrOK && decide (0 ≤ s.off ∧ s.off+s.width ≤ minimum)
theorem survives {minimum : Nat} {s : Store} (ok : checked minimum s = true)
    {base n top : Int} (valid : minimum ≤ n) (loan : base+n ≤ top-8 ∨ top ≤ base)
    {a b : Int → α} (effect : writesWithin a b (base+s.off) (base+s.off+s.width)) : savedBytes a b top := by
  have h := (Bool.and_eq_true_iff.mp ok).2
  have fit : 0 ≤ s.off ∧ s.off+s.width ≤ minimum := of_decide_eq_true h
  apply inLoan effect (lo := base) (hi := base+n) _ loan; omega
def actual : List (Nat × Store) := [@0@]
theorem checkedStores : actual.all (fun r => checked r.1 r.2) = true := by decide +kernel
theorem savedBytes {k s} (physical : (k,s) ∈ actual) {base n top : Int}
    (valid : k ≤ n) (loan : base+n ≤ top-8 ∨ top ≤ base)
    {a b : Int → α} (effect : writesWithin a b (base+s.off) (base+s.off+s.width)) :
    Norito.Release.LinkSlotMemory.savedBytes a b top :=
  survives (List.all_eq_true.mp checkedStores _ physical) valid loan effect
#print axioms checkedStores
#print axioms savedBytes
end CrcEdges
