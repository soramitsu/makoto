import HostHeapAcyclicCost

/-! Charge each live frame for its remaining spines. Entering a branch
    or a direct call uses cost charged to its source. Returning early
    can discard any amount of pending work. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Acyclic
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {C : Type} {p : Schema.Program} {cur : Cursor C}

inductive Pending (p : Schema.Program) (cur : Cursor C) : Spine C → Nat → Prop where
  | nil : Pending p cur [] 0
  | block {x : C} {k : Spine C} {i j : Nat} :
      Rated p (cur.rest x) i → Pending p cur k j → Pending p cur (.block x::k) (i+j)

inductive Suspended (p : Schema.Program) (cur : Cursor C) : List (Raw.Frame C) → Nat → Prop where
  | nil : Suspended p cur [] 0
  | cons {f : Raw.Frame C} {tail : List (Raw.Frame C)} {i j : Nat} :
      Pending p cur f.stack i → Suspended p cur tail j → Suspended p cur (f::tail) (i+j)

def Covered (p : Schema.Program) (cur : Cursor C) (c : Raw.Config C) (n : Nat) :=
  ∃ i j, Pending p cur c.live.stack i ∧ Suspended p cur c.saved j ∧ n = i+j

variable {n i j : Nat} {b : Budget} {c : Raw.Config C} {op : Raw.Op}

theorem initial {xs : Block} {fid : Nat} {lock : Bool} (ok : Rated p xs n) :
    Pending p cur (Raw.start cur fid xs lock).stack n :=
  .block (i := n) (j := 0) (by rw [cur.init];exact ok) .nil

theorem action (live : Pending p cur c.live.stack i) (stack : Suspended p cur c.saved j)
    (ok : Allowed p n op) (go : (Raw.act cur b c op).status = .running) :
    ∃ m, Covered p cur (Raw.act cur b c op).state m ∧ m ≤ i+j+n := by
  cases op with
  | loop | jump => contradiction
  | fault | switch => contradiction
  | next => exact ⟨i+j,⟨_,_,live,stack,rfl⟩,by omega⟩
  | enter xs =>
    have code : Rated p (cur.rest (cur.start xs)) n := by rw [cur.init];exact ok
    exact ⟨n+i+j,⟨_,_,.block code live,stack,rfl⟩,by omega⟩
  | call fid lock fold xs =>
    simp only [Raw.act] at go ⊢
    split at go
    · contradiction
    rename_i safe
    rw [if_neg safe]
    have paid : Rated p xs n := ok
    exact ⟨n+(i+j),⟨_,_,initial paid,.cons live stack,rfl⟩,by omega⟩
  | ret =>
    cases frames : c.saved with
    | nil => simp [Raw.act,frames] at go
    | cons f fs =>
      rw [frames] at stack
      cases stack with
      | cons top tail =>
        simp only [Raw.act,frames]
        exact ⟨_,⟨_,_,top,tail,rfl⟩,by omega⟩

#print axioms initial
#print axioms action
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Acyclic
