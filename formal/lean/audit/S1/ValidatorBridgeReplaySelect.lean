import ValidatorBridgeReplayMax

/-! Derive the route from the original bodies. A successful ordinary
    replay includes all bodies. Otherwise take the greatest host set.
    In either case no other replay can cover an omitted body. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Replay
open Schema Raw Raw.Full Static Interprocedural
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Automatic

def choose (p : Schema.Program) (n : Nat) : Scope :=
  if (bodies p).all fun i => (examine p n .ordinary i).isSome then .ordinary
  else .host (Maximum.slots p n)

def kept (p : Schema.Program) (n : Nat) := entries p (choose p n)

variable {p : Schema.Program} {n i : Nat} {scope : Scope}
    {bs : List UInt8} {whole : Bool} {claim : Array UInt8} {xs : List Frame}

theorem listed (p : Schema.Program) (n : Nat) : (kept p n).Sublist (bodies p) := by
  unfold kept choose
  split
  · exact List.Sublist.refl _
  exact Maximum.smaller _ _ _ _

theorem distinct (p : Schema.Program) (n : Nat) : (kept p n).Nodup :=
  (listed p n).nodup (Maximum.distinct p)

theorem recover {ids all : List Nat} (sub : ids.Sublist all) (unique : all.Nodup) :
    all.filter ids.contains = ids := by
  induction sub with
  | slnil => rfl
  | @cons ids all i sub ih =>
    obtain ⟨fresh,u⟩ := List.nodup_cons.mp unique
    have new : i ∉ ids := fun mem => fresh (sub.subset mem)
    simp [new,ih u]
  | @cons_cons ids all i sub ih =>
    obtain ⟨fresh,u⟩ := List.nodup_cons.mp unique
    have eq : all.filter (i::ids).contains = all.filter ids.contains := by
      apply List.filter_congr
      intro j mem
      have ne : j ≠ i := by rintro rfl; contradiction
      simp [ne]
    rw [List.filter_cons,eq,ih u]
    simp

theorem ready (p : Schema.Program) (n : Nat) (mem : i ∈ kept p n) :
    (examine p n (choose p n) i).isSome = true := by
  unfold kept at mem
  unfold choose at mem ⊢
  split
  · rename_i yes
    rw [if_pos yes] at mem
    exact List.all_eq_true.mp yes i mem
  rw [if_neg (by assumption)] at mem
  exact List.filter_eq_self.mp (Maximum.stable p n) i mem

theorem covers (ok : replay bs n scope whole claim = some (p,xs)) :
    entries p scope ⊆ kept p n := by
  obtain ⟨_,_,same,_,test⟩ := restored ok
  unfold kept choose
  split
  · intro i mem
    rw [← same] at mem
    obtain ⟨x,inside,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,_,_,index,body,_⟩ := passed (test _ inside)
    exact bodySlot.mpr ⟨_,_,index,body⟩
  rename_i no
  cases scope with
  | host ids => exact (Maximum.included ok).1
  | ordinary =>
    exfalso
    apply no
    apply List.all_eq_true.mpr
    intro i mem
    change i ∈ entries p .ordinary at mem
    rw [← same] at mem
    obtain ⟨x,inside,rfl⟩ := List.mem_map.mp mem
    exact Option.isSome_iff_exists.mpr ⟨x,test _ inside⟩

theorem available (read : Goal.Subset.readCore bs = some p) :
    i ∈ kept p n ↔ ∃ scope claim xs, i ∈ entries p scope ∧
      replay bs n scope false claim = some (p,xs) := by
  constructor
  · intro mem
    have shape := distinct p n
    have nonempty : kept p n ≠ [] := by
      cases h : kept p n <;> simp [h] at mem ⊢
    obtain ⟨frames,run⟩ := Maximum.mapped (fun j mem => ready (i := j) p n mem)
    refine ⟨choose p n,render p frames,frames,mem,?_⟩
    unfold kept at run shape nonempty
    simp [replay,read,shape,nonempty,guard,run]
  rintro ⟨scope,claim,xs,mem,ok⟩
  exact covers ok mem

#print axioms listed
#print axioms recover
#print axioms covers
#print axioms available
end Automatic
end Makoto.S1.ValidatorBridge.Flow.Joins.Replay
