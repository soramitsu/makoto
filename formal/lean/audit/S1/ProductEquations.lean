import ProductRows

/-! Relate the two possible signs of a failed invariant to the nonzero
    rows sent to the actual checker. All unused columns can be zero. -/
namespace Makoto.S1.Raw.Full.Goal.Cert.Product
open NativeProof
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

private theorem negative : (-1 : BitVec 128).toInt = -1 := rfl
private theorem positive : (1 : BitVec 128).toInt = 1 := rfl
private theorem zero : (0 : BitVec 128).toInt = 0 := rfl

theorem outerEquation (lo : Ok outer0) (hi : Ok outer1) (m j : Int)
    (bound : j ≤ m) (exit : m ≤ j) : j = m := by
  let xs := [0,0,m,j,0,0,0,0,0,0,0,0]
  apply Int.le_antisymm
  · apply Int.le_of_not_gt; intro h
    clear exit
    apply refute lo xs (by simp [outer0,xs])
    simp only [outer0,xs,List.forall_mem_cons,
      NativeProof.value,dot,HostMatrix.sourceRow,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.map_some,Option.getD_some,negative,positive,zero]
    simp
    constructor
    · clear bound; omega
    · clear h; omega
  · apply Int.le_of_not_gt; intro h
    clear bound
    apply refute hi xs (by simp [outer1,xs])
    simp only [outer1,xs,List.forall_mem_cons,
      NativeProof.value,dot,HostMatrix.sourceRow,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.map_some,Option.getD_some,negative,positive,zero]
    simp
    constructor
    · clear exit; omega
    · clear h; omega

theorem innerEquation (lo : Ok inner0) (hi : Ok inner1) (p s j a b c d : Int)
    (prior : s = p + j) (step : a = s + 1) (assign : b = a)
    (inc : c = j + 1) (next : d = c) : b = p + d := by
  let xs := [0,p,0,d,b,0,0,0,0,0,s,j,a,c]
  apply Int.le_antisymm
  · apply Int.le_of_not_gt; intro h
    apply refute lo xs (by simp [inner0,xs])
    simp only [inner0,xs,List.forall_mem_cons,
      NativeProof.value,dot,HostMatrix.sourceRow,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.map_some,Option.getD_some,negative,positive,zero]
    simp
    -- For each row use only its corresponding premise or failed claim.
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · clear prior step assign inc next; omega
    · clear h step assign inc next; omega
    · clear h prior assign inc next; omega
    · clear h prior step inc next; omega
    · clear h prior step assign next; omega
    · clear h prior step assign inc; omega
  · apply Int.le_of_not_gt; intro h
    apply refute hi xs (by simp [inner1,xs])
    simp only [inner1,xs,List.forall_mem_cons,
      NativeProof.value,dot,HostMatrix.sourceRow,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.map_some,Option.getD_some,negative,positive,zero]
    simp
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · clear prior step assign inc next; omega
    · clear h step assign inc next; omega
    · clear h prior assign inc next; omega
    · clear h prior step inc next; omega
    · clear h prior step assign next; omega
    · clear h prior step assign inc; omega

end Makoto.S1.Raw.Full.Goal.Cert.Product
