import ValidatorBridgeReplayLift

/-! Select the largest closed host replay from source. Begin with
    all executable bodies. Removing a rejected caller can only
    restrict later passes. Stop when a complete pass drops no slot. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Replay
open Schema Raw Raw.Full Static Interprocedural
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Maximum

def prune (p : Schema.Program) (n : Nat) (ids : List Nat) :=
  ids.filter fun i => (examine p n (.host ids) i).isSome

def descend (p : Schema.Program) (n : Nat) : Nat → List Nat → List Nat
  | 0,ids => ids
  | steps+1,ids =>
    let next := prune p n ids
    if next.length == ids.length then ids else descend p n steps next

def slots (p : Schema.Program) (n : Nat) := descend p n (bodies p).length (bodies p)

variable {p : Schema.Program} {n i steps : Nat} {ids : List Nat} {xs : List Frame}
    {bs : List UInt8} {whole : Bool} {claim : Array UInt8}

theorem distinct (p : Schema.Program) : (bodies p).Nodup := by
  have sub (pairs : List (Func × Nat)) :
      (pairs.filterMap fun (f,j) => if f.body.isSome then some j else none).Sublist
        (pairs.map Prod.snd) := by
    induction pairs with
    | nil => exact .slnil
    | cons head tail ih =>
      obtain ⟨g,j⟩ := head
      cases h : g.body.isSome
      · simpa [h] using ih.cons j
      simpa [h] using ih.cons_cons j
  apply (sub p.fns.zipIdx).nodup
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

theorem smaller (p : Schema.Program) (n steps : Nat) (ids : List Nat) :
    (descend p n steps ids).Sublist ids := by
  induction steps generalizing ids with
  | zero => exact List.Sublist.refl _
  | succ steps ih =>
    rw [descend]
    split
    · exact List.Sublist.refl _
    exact (ih _).trans List.filter_sublist

theorem stops (enough : ids.length ≤ steps) :
    prune p n (descend p n steps ids) = descend p n steps ids := by
  induction steps generalizing ids with
  | zero =>
    have h : ids = [] := List.length_eq_zero_iff.mp (by omega)
    subst ids
    rfl
  | succ steps ih =>
    rw [descend]
    split
    · exact (show (prune p n ids).Sublist ids from List.filter_sublist).eq_of_length
        (beq_iff_eq.mp (by assumption))
    rename_i changed
    have less : (prune p n ids).length ≤ ids.length := List.length_filter_le _ _
    simp only [beq_iff_eq] at changed
    exact ih (by omega)

theorem survives (passes : prune p n ids = ids) {initial : List Nat} (inc : ids ⊆ initial)
    (steps : Nat) : ids ⊆ descend p n steps initial := by
  induction steps generalizing initial with
  | zero => exact inc
  | succ steps ih =>
    rw [descend]
    split
    · exact inc
    apply ih
    intro j mem
    obtain ⟨x,ok⟩ := Option.isSome_iff_exists.mp (List.filter_eq_self.mp passes j mem)
    exact List.mem_filter.mpr ⟨inc mem,Option.isSome_iff_exists.mpr ⟨x,Widen.frame inc ok⟩⟩

theorem stable (p : Schema.Program) (n : Nat) : prune p n (slots p n) = slots p n :=
  stops (Nat.le_refl _)

theorem greatest (passes : prune p n ids = ids) : ids ⊆ slots p n := by
  apply survives passes
  intro i mem
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp (List.filter_eq_self.mp passes i mem)
  obtain ⟨_,f,code,index,body,_⟩ := passed ok
  exact bodySlot.mpr ⟨f,code,index,body⟩

theorem included (ok : replay bs n (.host ids) whole claim = some (p,xs)) :
    ids ⊆ slots p n ∧ ∀ x ∈ xs, examine p n (.host (slots p n)) x.slot = some x := by
  obtain ⟨_,_,same,_,test⟩ := restored ok
  change xs.map Frame.slot = ids at same
  have sub : ids ⊆ slots p n := by
    apply greatest
    apply List.filter_eq_self.mpr
    intro i mem
    rw [← same] at mem
    obtain ⟨x,inside,rfl⟩ := List.mem_map.mp mem
    exact Option.isSome_iff_exists.mpr ⟨x,test x inside⟩
  exact ⟨sub,fun x mem => Widen.frame sub (test x mem)⟩

theorem mapped {α β : Type} {f : α → Option β} {as : List α}
    (ok : ∀ a ∈ as, (f a).isSome = true) :
    ∃ ys, as.mapM f = some ys := by
  induction as with
  | nil => exact ⟨[],rfl⟩
  | cons a as ih =>
    obtain ⟨x,first⟩ := Option.isSome_iff_exists.mp (ok a (by simp))
    obtain ⟨xs,rest⟩ := ih (fun b mem => ok b (List.mem_cons_of_mem _ mem))
    exact ⟨x::xs,by simp [List.mapM_cons,first,rest]⟩

theorem possible (read : Goal.Subset.readCore bs = some p) :
    i ∈ slots p n ↔ ∃ ids claim xs, i ∈ ids ∧
      replay bs n (.host ids) false claim = some (p,xs) := by
  constructor
  · intro mem
    have shape : (slots p n).Nodup := (smaller _ _ _ _).nodup (distinct p)
    have someSlots : (slots p n).isEmpty = false := by
      cases h : slots p n <;> simp [h] at mem ⊢
    obtain ⟨frames,run⟩ := mapped (List.filter_eq_self.mp (stable p n))
    refine ⟨slots p n,render p frames,frames,mem,?_⟩
    simp [replay,entries,read,shape,someSlots,guard,run]
  rintro ⟨ids,claim,xs,mem,ok⟩
  exact (included ok).1 mem

#print axioms distinct
#print axioms smaller
#print axioms stable
#print axioms greatest
#print axioms included
#print axioms possible
end Maximum
end Makoto.S1.ValidatorBridge.Flow.Joins.Replay
