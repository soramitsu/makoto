import HeaderWire
import Std.Tactic.BVDecide
namespace HeaderStoreWordBits
theorem assembled (n : BitVec 64) (f : Nat → BitVec 8)
    (bytes : ∀ j < 8, f (23+j) = (n >>> (j*8)).setWidth 8) : Norito.Release.HeaderContract.word f 23 8 = n := by
  have h0 : f 23 = (n >>> (0:Nat)).setWidth 8 := bytes 0 (by decide)
  have h1 : f 24 = (n >>> (8:Nat)).setWidth 8 := bytes 1 (by decide)
  have h2 : f 25 = (n >>> (16:Nat)).setWidth 8 := bytes 2 (by decide)
  have h3 : f 26 = (n >>> (24:Nat)).setWidth 8 := bytes 3 (by decide)
  have h4 : f 27 = (n >>> (32:Nat)).setWidth 8 := bytes 4 (by decide)
  have h5 : f 28 = (n >>> (40:Nat)).setWidth 8 := bytes 5 (by decide)
  have h6 : f 29 = (n >>> (48:Nat)).setWidth 8 := bytes 6 (by decide)
  have h7 : f 30 = (n >>> (56:Nat)).setWidth 8 := bytes 7 (by decide)
  simp only [Norito.Release.HeaderContract.word,Nat.reduceAdd,Nat.reduceMul,h0,h1,h2,h3,h4,h5,h6,h7]
  bv_decide (config := {binaryProofs := false,trimProofs := false})
end HeaderStoreWordBits
namespace HeaderStoreWordBits.Audit
CORE_AUDIT
run_cmd checkCoreAxioms `HeaderStoreWordBits.assembled true
end HeaderStoreWordBits.Audit
