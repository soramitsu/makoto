import EchoTyped

/-! The worker borrows just the live prefix for frame, then shifts
    the full 4096-byte buffer. Relate those two views pointwise. -/
namespace Makoto.S1.Raw.Full.Goal.EchoBuffer
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Ready (xs : List Int) (used : Nat) : Prop where
  sized : xs.length = 4096
  bytes : EchoParse.Bytes xs
  fits : used ≤ 4096

abbrev view (xs : List Int) (used : Nat) := xs.take used
abbrev first (xs : List Int) (used : Nat) := EchoFrameInput.expected (view xs used) 4096
abbrev overflow : Nat := 18446744073709551615

variable {xs ys : List Int} {used k : Nat} {p : Program}

theorem Ready.length (ready : Ready xs used) : (view xs used).length = used := by
  rw [view,List.length_take,ready.sized,Nat.min_eq_left ready.fits]

theorem index (xs : List Int) (i : Nat) (bound : i < xs.length) :
    Makoto.Seq.get xs i = xs[i] := by
  simp [Makoto.Seq.get,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound]

theorem Ready.prefix (ready : Ready xs used) : EchoParse.Bytes (view xs used) := by
  intro i lo hi
  unfold Makoto.Seq.len at hi
  rw [← Int.toNat_of_nonneg lo] at hi ⊢
  have small : i.toNat < (view xs used).length := by omega
  have inside : i.toNat < xs.length := by
    rw [ready.length] at small
    rw [ready.sized]
    exact Nat.lt_of_lt_of_le small ready.fits
  have safe := ready.bytes i.toNat (by omega) (by unfold Makoto.Seq.len; omega)
  rw [index _ _ inside] at safe
  rw [index _ _ small,List.getElem_take]
  exact safe

theorem Ready.cases (ready : Ready xs used) :
    (first xs used = 0 ∧ used < 4096 ∧ 10 ∉ view xs used) ∨
    (first xs used = overflow ∧ used = 4096 ∧ 10 ∉ view xs used) ∨
    (first xs used = (view xs used).idxOf 10 + 1 ∧ first xs used ≤ used ∧ 10 ∈ view xs used) := by
  have low := ready.fits
  have occurs := List.idxOf_lt_length_iff (a := (10 : Int)) (l := view xs used)
  rw [ready.length] at occurs
  unfold first EchoFrameInput.expected
  rw [ready.length,Nat.min_eq_right low]
  split
  · exact .inr (.inr ⟨rfl,by omega,occurs.mp (by assumption)⟩)
  · split
    · exact .inr (.inl ⟨rfl,by omega,mt occurs.mpr (by assumption)⟩)
    · exact .inl ⟨rfl,by omega,mt occurs.mpr (by assumption)⟩

theorem Ready.frame (ready : Ready xs used) (frames : EchoTyped.Frames p) :
    EchoTyped.Returns p 20 [EchoParse.input (view xs used),number 4096 .Usize] fun out =>
      out.value = number (first xs used) .Usize ∧
      out.memory.live.store.locals[0]? = some (EchoParse.input (view xs used)) := by
  exact frames _ _ ready.prefix (by rw [ready.length]; have := ready.fits; omega) (by decide)

theorem shifted (ready : Ready xs used) (size : ys.length = xs.length)
    (eq : ∀ i : Int, 0 ≤ i → i < (used : Int) - k →
      Makoto.Seq.get ys i = Makoto.Seq.get xs (i + k)) :
    view ys (used-k) = (view xs used).drop k := by
  have le := ready.fits
  apply List.ext_getElem
  · rw [List.length_drop,ready.length,view,List.length_take,size,ready.sized,Nat.min_eq_left (by omega)]
  intro i a b
  rw [List.getElem_take,List.getElem_drop,List.getElem_take]
  rw [List.length_drop,ready.length] at b
  have hi : i < ys.length := by rw [size,ready.sized]; omega
  have hj : k+i < xs.length := by rw [ready.sized]; omega
  have same := eq i (by omega) (by omega)
  rw [show (i : Int) + k = ↑(k+i) by omega,index _ _ hi,index _ _ hj] at same
  exact same

theorem Ready.shift (ready : Ready xs used) (shifts : EchoTyped.Shifts p) (le : k ≤ used) :
    EchoTyped.Returns p 6 (EchoShiftInput.args xs k used) fun out =>
      out.value = Full.unit ∧ ∃ ys, out.memory.live.store.locals[0]? = some (EchoParse.input ys) ∧
      Ready ys (used-k) ∧ view ys (used-k) = (view xs used).drop k := by
  obtain ⟨f,code,slot,body,run⟩ := shifts xs k used ready.bytes
    (by rw [ready.sized]; decide) le (by rw [ready.sized]; exact ready.fits)
  refine ⟨f,code,slot,body,?_⟩
  intro stream
  obtain ⟨d,t,good⟩ := run stream
  refine ⟨d,t,?_⟩
  intro b depth steps fuel room
  obtain ⟨out,ran,⟨unit,ys,read,bytes,size,eq⟩,post⟩ := good b depth steps fuel room
  exact ⟨out,ran,⟨unit,ys,read,⟨size.trans ready.sized,bytes,Nat.le_trans
    (Nat.sub_le _ _) ready.fits⟩,shifted ready size eq⟩,post⟩

#print axioms Ready.cases
#print axioms Ready.frame
#print axioms Ready.shift
end Makoto.S1.Raw.Full.Goal.EchoBuffer
