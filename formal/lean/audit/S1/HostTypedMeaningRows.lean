import HostTypedMeaningRules

/-! A logical list can arise from a slice, an array, a literal, an
    update or a loan. Characterize the guards pointwise and keep the
    same integer list across the two interpretations. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Bounded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

inductive Width where
  | byte | word
  deriving DecidableEq

def Width.ty : Width → IntTy
  | .byte => .U8
  | .word => .U64

def Width.top (w : Width) := high w.ty

def InRange (w : Width) (n : Int) := 0 ≤ n ∧ n ≤ w.top
def All (w : Width) (xs : List Int) := ∀ n ∈ xs, InRange w n

variable {w : Width} {n : Int} {xs : List Int}

theorem fromRange (ok : Data.inRange w.ty n = true) : InRange w n := by
  letI : Meaning := WorkspaceModel.model
  rw [between] at ok
  cases w <;> exact ok

theorem allWithin (ok : All w xs) : Within w.top xs := by
  intro i lo hi
  have idx : i.toNat < xs.length := by unfold Makoto.Seq.len at hi; omega
  simpa only [Makoto.Seq.get,if_pos lo,List.getD,List.getElem?_eq_getElem idx,Option.getD_some]
    using ok _ (List.getElem_mem idx)

theorem fromWithin (ok : Within w.top xs) : All w xs := by
  intro n mem
  obtain ⟨j,inBounds,rfl⟩ := List.mem_iff_getElem.mp mem
  have h := ok (j : Int) (by omega) (by unfold Makoto.Seq.len; omega)
  simpa [InRange,Makoto.Seq.get,List.getD,inBounds] using h

theorem get (ok : All w xs) (i : Int) : InRange w (Makoto.Seq.get xs i) := by
  have zero : InRange w 0 := by cases w <;> exact ⟨by decide,by decide⟩
  unfold Makoto.Seq.get
  split
  · unfold List.getD
    cases h : xs[i.toNat]? with
    | none => exact zero
    | some x => exact ok _ (List.mem_of_getElem? h)
  exact zero

theorem set (ok : All w xs) (i : Int) (value : InRange w n) :
    All w (Makoto.Seq.update xs i n) := by
  unfold Makoto.Seq.update
  split
  · intro y mem
    obtain ⟨j,idx⟩ := List.mem_iff_getElem?.mp mem
    rw [List.getElem?_set] at idx
    split at idx
    · split at idx <;> try contradiction
      cases idx
      exact value
    exact ok y (List.mem_of_getElem? idx)
  exact ok

theorem loan (ok : All w xs) (lo hi : Int) :
    All w ((xs.drop lo.toNat).take (hi-lo).toNat) := by
  intro n mem
  exact ok n (List.mem_of_mem_drop (List.mem_of_mem_take mem))

theorem write (xs : List Int) (i n : Int) :
    Image.node .list (replace (row xs).children i (.int n)) = row (Makoto.Seq.update xs i n) := by
  simp only [row,Image.childrenNode,replace,Makoto.Seq.update]
  split <;> simp [List.map_set]

theorem part (xs : List Int) (lo hi : Int) :
    Image.node .list (((row xs).children.drop lo.toNat).take (hi-lo).toNat) =
      row ((xs.drop lo.toNat).take (hi-lo).toNat) := by
  simp [row,List.map_take,List.map_drop]

theorem lookup (xs : List Int) (i : Int) (t : IntTy) (p : Program) :
    nth (Goal.default p (.Int t)) (row xs).children i = .int (Makoto.Seq.get xs i) := readRow xs i

#print axioms allWithin
#print axioms fromWithin
#print axioms get
#print axioms set
#print axioms loan
#print axioms write
#print axioms part
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Bounded
