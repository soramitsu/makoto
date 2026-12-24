import CoreVCNativeShortWire

/-! A large receipt can be reduced one branch at a time. The length
conditions prevent zip from hiding a missing branch or surplus weight
vector. The index is into the actual packed rows, in the original order. -/
namespace Makoto.S1.CoreVC.Native.ShortWire
open NativeProof EvidenceReplay
set_option autoImplicit false

def atIndex (f : Nat) (p : Option (Nat × Branches)) (ws : List Weights) (i : Nat) : Bool :=
  match ((pack p).getD [] |>.zip ws)[i]? with
  | none => false
  | some (b,w) => ShortReplay.quick f b w

theorem byIndex {n f : Nat} {p : Option (Nat × Branches)} {ws : List Weights}
    (size : (pack p).map List.length = some n) (pos : 0 < n) (len : ws.length = n)
    (all : ∀ i, i < n → atIndex f p ws i = true) : verify f p ws = some () := by
  obtain ⟨ms,eq,rfl⟩ := Option.map_eq_some_iff.mp size
  have yes : (ms.zip ws).all (fun (b,w) => ShortReplay.quick f b w) = true := by
    apply List.all_eq_true.mpr
    intro pair mem
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hi
    simp only [List.length_zip,len,Nat.min_self] at lt
    simpa only [atIndex,eq,Option.getD_some,hi] using all i lt
  have nz : ms ≠ [] := by intro h; simp [h] at pos
  simp [verify,eq,nz,len,yes,guard]

#print axioms byIndex
end Makoto.S1.CoreVC.Native.ShortWire
