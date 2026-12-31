import EchoModel
import HostWorkspaceEq
import DataLemmaSum

/-! Recursive Windows declarations guard their first argument at every
    call. These are the quantified tests emitted by sequenceDomain. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def Within (top : Int) (xs : List Int) : Prop :=
  ∀ i : Int, 0 ≤ i → i < Makoto.Seq.len xs →
    0 ≤ Makoto.Seq.get xs i ∧ Makoto.Seq.get xs i ≤ top

abbrev BytesOK := Within 255
abbrev WordsOK := Within 18446744073709551615

def row (xs : List Int) := Image.node .list (xs.map Image.int)
def prior (xs : List Int) := Makoto.Seq.subrange xs 0 (Makoto.Seq.len xs - 1)
def slot (xs : List Int) (i : Int) := Makoto.Seq.update xs i ((i+1) % 256)

def Inside (xs : List Int) (i : Int) : Prop :=
  BytesOK xs ∧ ((0 ≤ i ∧ i < Makoto.Seq.len xs) ∧ i < 8)

theorem priorSize (xs : List Int) : (prior xs).length = xs.length - 1 := by
  simp only [prior,Makoto.Seq.subrange,Makoto.Seq.len,List.length_take,List.length_drop]
  omega

theorem withinPrior {top : Int} {xs : List Int} (ok : Within top xs) :
    Within top (prior xs) := by
  intro i lo hi
  simp only [Makoto.Seq.len,priorSize] at hi
  have before : i.toNat < (Makoto.Seq.len xs).toNat - 1 := by
    unfold Makoto.Seq.len
    omega
  have same : Makoto.Seq.get (prior xs) i = Makoto.Seq.get xs i := by
    simp [Makoto.Seq.get,prior,Makoto.Seq.subrange,List.getD,before]
  rw [same]
  exact ok i lo (by unfold Makoto.Seq.len; omega)

theorem withinSlot {xs : List Int} {i : Int} (ok : Inside xs i) (nz : i ≠ 0) :
    Inside (slot xs i) (i - 1) := by
  obtain ⟨bytes,⟨lo,hi⟩,last⟩ := ok
  have len : Makoto.Seq.len (slot xs i) = Makoto.Seq.len xs := by
    simp [slot,Makoto.Seq.update,lo,Makoto.Seq.len]
  refine ⟨?_,by rw [len]; omega⟩
  intro j lower upper
  rw [len] at upper
  have inside : i.toNat < xs.length := by unfold Makoto.Seq.len at hi; omega
  by_cases eq : i.toNat = j.toNat
  · have saved : Makoto.Seq.get (slot xs i) j = (i+1)%256 := by
      simp [slot,Makoto.Seq.get,Makoto.Seq.update,lo,lower,List.getD,← eq,
        List.getElem?_set_self inside]
    rw [saved]
    omega
  · have same : Makoto.Seq.get (slot xs i) j = Makoto.Seq.get xs j := by
      simp [slot,Makoto.Seq.get,Makoto.Seq.update,lo,List.getD,List.getElem?_set_ne eq]
    rw [same]
    exact bytes j lower upper

theorem readRow (xs : List Int) (i : Int) :
    WorkspaceModel.read8 (row xs) i = .int (Makoto.Seq.get xs i) := by
  simp only [WorkspaceModel.read8,row,Image.childrenNode,nth,Makoto.Seq.get,List.getD,List.getElem?_map]
  split
  · cases xs[i.toNat]? <;> rfl
  · rfl

theorem writeRow (xs : List Int) (i : Int) :
    WorkspaceModel.write8 (row xs) i = row (slot xs i) := by
  simp only [WorkspaceModel.write8,WorkspaceModel.add8,row,Image.childrenNode,replace,
    slot,Makoto.Seq.update]
  split <;> simp [List.map_set]

#print axioms withinPrior
#print axioms withinSlot
#print axioms readRow
#print axioms writeRow
end Makoto.S1.Raw.Full.Goal.WindowsMeaning
