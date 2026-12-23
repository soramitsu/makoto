import MultiFrameCells

/-! Establish both snapshots at initialization, at inner reset, after
the mixed helper and when leaving the inner loop on a false test. -/
namespace Makoto.S1.MultiFrame
open Projection
open Cross (Facts Vars less)

variable {q : Shape} {site n r s cap k : Nat} {kind : String} {vs : Vars} {hs : Facts}

theorem declarations_valid (room : q.Room) : Valid q.declarations := by
  simp only [Shape.declarations,valid_cons,valid_nil,and_true]
  refine ⟨fun _ h => checked_read h room.1 (old_snap h).1,?_,?_,?_⟩
  · intro τ h
    have pre := (holds_append.mp h).1
    exact checked_read pre room.2 (old_snap pre).2.1
  · intro τ h
    obtain ⟨pre,arr⟩ := holds_append.mp h
    exact checked_read (input_iff.mp pre).1 room.1
      ((Forest.arrays_iff.mp arr) 0 (by change 0 < 3; decide)).1
  intro τ h
  obtain ⟨pre,arr⟩ := holds_append.mp (holds_append.mp h).1
  exact checked_read (input_iff.mp pre).1 room.2
    ((Forest.arrays_iff.mp arr) 2 (by change 2 < 3; decide)).1

theorem cut_valid (room : q.Room) (pre : ∀ ρ, Holds ρ hs → Holds ρ q.entry) :
    Valid (q.cutRows site r n cap vs hs) := by
  simp only [Shape.cutRows,valid_cons,valid_nil,and_true]
  refine ⟨?_,?_,?_,?_⟩
  · intro τ h
    obtain ⟨ctx,a,_⟩ := cut_iff.mp h
    exact checked_read (pre τ ctx) room.1 a.1
  · intro τ h
    have entry := pre τ (cut_iff.mp h).1
    exact checked_read entry room.1 (old_snap entry).1
  · intro τ h
    obtain ⟨ctx,_,c,_⟩ := cut_iff.mp (holds_append.mp h).1
    exact checked_read (pre τ ctx) room.2 c.1
  intro τ h
  have entry := pre τ (cut_iff.mp (holds_append.mp h).1).1
  exact checked_read entry room.2 (old_snap entry).2.1

theorem frames_valid (room : q.Room)
    (pre : ∀ ρ, Holds ρ hs → Holds ρ q.entry ∧ Snap q ρ r s ∧ (less n cap).eval ρ 0) :
    Valid (q.frames site n r s cap k kind vs hs) := by
  simp only [Shape.frames,valid_cons,valid_nil,and_true]
  refine ⟨fun τ h => (pre τ h).2.2,?_,?_,?_,?_,?_,?_⟩
  · intro τ h
    obtain ⟨entry,snap,_⟩ := pre τ (holds_append.mp h).1
    exact checked_read entry room.1 snap.1
  · intro τ h
    have entry := (pre τ (holds_append.mp h).1).1
    exact checked_read entry room.1 (old_snap entry).1
  · exact fun τ h => (pre τ (holds_append.mp h).1).2.1.2.2.1
  · intro τ h
    obtain ⟨entry,snap,_⟩ := pre τ (holds_append.mp (holds_append.mp h).1).1
    exact checked_read entry room.2 snap.2.1
  · intro τ h
    have entry := (pre τ (holds_append.mp (holds_append.mp h).1).1).1
    exact checked_read entry room.2 (old_snap entry).2.1
  exact fun τ h => (pre τ (holds_append.mp (holds_append.mp h).1).1).2.1.2.2.2

theorem outside_valid (safe : q.Safe) : Valid q.outside := by
  simp only [Shape.outside,ArrayCall.valid_append,Shape.finish,valid_cons,valid_nil,and_true]
  refine ⟨⟨⟨frames_valid safe.1 ?_,cut_valid safe.1 (fun _ => from_init)⟩,
    frames_valid safe.1 ?_⟩,?_,fun _ h => Grid.dec_word (state h).2.2⟩
  · intro τ h
    have entry := from_init h
    have lim := (entry_iff.mp entry).2.2.2.2.2
    have eq : τ.ints 6 = τ.ints 5 := (Cross.asNum_iff.mp (holds_append.mp h).2).1
    refine ⟨entry,old_snap entry,?_⟩
    change τ.ints 6 ≤ ↑q.u
    have := safe.2.1
    omega
  · intro τ h
    obtain ⟨reset,snap,_⟩ := state h
    obtain ⟨entry,_,le,_⟩ := from_reset reset
    exact ⟨entry,snap,le⟩
  exact fun _ h => (from_reset (state (holds_append.mp h).1).1).2.2.2.1

theorem inside_valid (safe : q.Safe) : Valid q.inside := by
  simp only [Shape.inside,ArrayCall.valid_append,Shape.finish,valid_cons,valid_nil,and_true]
  refine ⟨⟨⟨frames_valid safe.1 ?_,cut_valid safe.1 (fun _ h => (from_reset h).1)⟩,
    frames_valid safe.1 ?_⟩,?_,fun _ h => Grid.dec_word (state h).2.2⟩
  · intro τ h
    obtain ⟨entry,snap,_,_,i,_,lt⟩ := from_reset h
    have lim := (entry_iff.mp entry).2.2.2.2.2
    have eq : τ.ints 13 = τ.ints 5 := (Cross.asNum_iff.mp (holds_append.mp h).2).1
    refine ⟨entry,snap,?_⟩
    change τ.ints 13 ≤ ↑q.v
    have := safe.2.2.1 (by omega)
    omega
  · intro τ h
    obtain ⟨entry,_,le,_⟩ := from_down (body_iff.mp (holds_append.mp h).1).1.1
    exact ⟨entry,preserved safe h,le⟩
  exact fun _ h => (from_down (body_iff.mp
    (holds_append.mp (holds_append.mp h).1).1).1.1).2.2.2.1

theorem exit_valid (safe : q.Safe) : Valid q.exit := by
  simp only [Shape.exit,valid_cons,valid_nil,and_true]
  constructor
  · intro τ h
    obtain ⟨init,⟨_,_,left,_⟩,_⟩ := state h
    have pre := (input_iff.mp (holds_append.mp init).1).2.1
    change (read 7 q.left).eval τ 0 < ↑q.post
    change (read 7 q.left).eval τ 0 = (read 0 q.left).eval τ 0 at left
    rw [left]
    exact Int.lt_of_lt_of_le pre (Int.ofNat_le.mpr safe.2.2.2.2.1)
  intro τ h
  obtain ⟨init,⟨_,_,_,right⟩,_⟩ := state h
  have pre := (input_iff.mp (holds_append.mp init).1).2.2
  change (read 8 q.right).eval τ 0 < ↑q.post'
  change (read 8 q.right).eval τ 0 = (read 2 q.right).eval τ 0 at right
  rw [right]
  exact Int.lt_of_lt_of_le pre (Int.ofNat_le.mpr safe.2.2.2.2.2)

theorem Shape.sufficient (bound : q.Bounded) (safe : q.Safe) : Valid q.goals := by
  simp only [goals,ArrayCall.valid_append]
  exact ⟨⟨⟨⟨⟨⟨Chain.helper_valid,declarations_valid safe.1⟩,outside_valid safe⟩,inside_valid safe⟩,
    sums_valid bound safe⟩,call_valid bound safe⟩,exit_valid safe⟩

end Makoto.S1.MultiFrame
