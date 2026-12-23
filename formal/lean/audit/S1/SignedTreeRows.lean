import SignedTreeGoals
import SignedSliceRows
import DispatchSufficient
import BlendContext

/-! A grant checks the original pair before assigning range aliases.
The nonempty preconditions use those aliases. Both steps are needed
to recover strictly ordered half-open ranges. -/
namespace Makoto.S1.SignedTree
open Projection
open Forest (Lengths)
open Cross (Vars Facts required)
open Blend.Actual (Space)
open Multi (Cell Fills scalar fills_cons)

set_option maxHeartbeats 1300000

variable {q : Shape} {h : Nat → Int} {ρ : Env} {r i : Nat} {vs : Vars} {hs : Facts}

def Fits (q : Shape) (h : Nat → Int) :=
  (q.ends.read h).call.Bounded 3 ∧ (q.ends.read h).call.Fits q.sizes 0

def offset (q : Shape) (h : Nat → Int) (i : Nat) := h (q.ends.slot i)

def Room (q : Shape) (h : Nat → Int) (r : Nat) :=
  offset q h (2*r) < offset q h (2*r+1) ∧
  offset q h (2*r+1) ≤ Forest.size q.sizes r

theorem fits_iff (casts : q.Casts h) :
    Fits q h ↔ Room q h 0 ∧ Room q h 1 ∧ Room q h 2 := by
  have a := casts 0 (by decide)
  have b := casts 1 (by decide)
  have d := casts 2 (by decide)
  have e := casts 3 (by decide)
  have f := casts 4 (by decide)
  have g := casts 5 (by decide)
  simp [Fits,Ends.read,SplitMix.Values.call,Forest.Call.Bounded,Forest.Arg.Bounded,
    Forest.Call.Fits,Forest.Arg.Fits,Room,offset,Ends.slot,Word] at a b d e f g ⊢
  omega

def Indices (q : Shape) (h : Nat → Int) (n : Nat) (ρ : Env) :=
  ∀ j < n, ρ.ints (q.k+j) = offset q h j

def LengthsAt (q : Shape) (ρ : Env) := Lengths ρ q.sizes q.cursor.root

def Ranges (q : Shape) (ρ : Env) (r : Nat) :=
  ρ.ints (q.k+2*r) < ρ.ints (q.k+2*r+1) ∧
    ρ.ints (q.k+2*r+1) ≤ (ρ.lists (q.cursor.root r)).length

theorem ranges_iff (idx : Indices q h 6 ρ) (lens : LengthsAt q ρ) (small : r < 3) :
    Ranges q ρ r ↔ Room q h r := by
  rw [Ranges,Nat.add_assoc q.k (2*r) 1,idx _ (by omega),idx _ (by omega),lens r small]
  rfl

theorem require (pre : Ranges q ρ r) (facts : Holds ρ (q.arg r)) :
    (required (q.cursor.root r) (q.k+9+2*r)).eval ρ 0 := by
  obtain ⟨⟨a,word⟩,⟨b,_⟩,_,upper⟩ := Cross.bounds_iff.mp facts
  apply (Cross.required_iff word.1 upper).mpr
  rw [a,b]
  exact pre.1

theorem pair_valid (pre : ∀ τ, Holds τ hs → Ranges q τ r) :
    Valid (q.pair r vs hs) := by
  simp only [Shape.pair,valid_cons,valid_nil,and_true]
  exact ⟨fun τ h => Int.le_of_lt (pre τ h).1,fun τ h => (pre τ h).2⟩

theorem ranges_valid (pre : ∀ τ, Holds τ hs → Ranges q τ 0 ∧ Ranges q τ 1 ∧ Ranges q τ 2) :
    Valid (q.ranges vs hs) := by
  simp only [Shape.ranges,Row.valid,row,ArrayCall.valid_append,valid_cons,valid_nil,and_true]
  refine ⟨⟨⟨pair_valid ?_,pair_valid ?_⟩,pair_valid ?_⟩,?_,?_,?_⟩ <;>
    intro τ h <;> simp only [holds_append] at h
  · exact (pre τ h.1).1
  · exact (pre τ h.1.1).2.1
  · exact (pre τ h.1.1.1).2.2
  · exact require (pre τ h.1.1.1.1).1 h.1.1.2
  · exact require (pre τ h.1.1.1.1).2.1 h.1.2
  · exact require (pre τ h.1.1.1.1).2.2 h.2

def probe (q : Shape) (h : Nat → Int) :=
  [scalar 0,scalar 0,scalar 0] ++
    (List.range 6).map fun j => ({number := offset q h j} : Cell)

theorem granted (x : ρ.ints 4 = 0)
    (z : ρ.ints (q.k+6+2) = 0)
    (one : ρ.options (q.k+6) = some 0) (two : ρ.options (q.k+6+1) = some 0) :
    Holds ρ q.cursor.grant := by
  simp [Shape.cursor,Chain.Cursor.grant,Chain.Cursor.alloc,Cross.unpack,holds_cons,holds_nil,
    Cross.someTest,E.eval,x,z,one,two,word]

theorem arg_bound (valid : Valid (q.pair r vs hs)) (pre : Holds ρ hs)
    (idx : Indices q h 6 ρ) (casts : q.Casts h)
    (alias : ∀ j < 6, ρ.ints (q.k+9+j) = offset q h j) (small : r < 3) :
    Holds ρ (q.arg r) := by
  simp only [Shape.pair,valid_cons,valid_nil,and_true] at valid
  have a := alias (2*r) (by omega)
  have b := alias (2*r+1) (by omega)
  have x := idx (2*r) (by omega)
  have y := idx (2*r+1) (by omega)
  apply Cross.bounds_iff.mpr
  simp only [E.eval,Nat.add_assoc q.k (2*r) 1,Nat.add_assoc (q.k+9) (2*r) 1,a,b,x,y]
  have ord : ρ.ints (q.k+2*r) ≤ ρ.ints (q.k+2*r+1) := valid.1 ρ pre
  have upper : ρ.ints (q.k+2*r+1) ≤ (ρ.lists (q.cursor.root r)).length := valid.2 ρ pre
  rw [Nat.add_assoc q.k (2*r) 1,x,y] at ord
  rw [Nat.add_assoc q.k (2*r) 1,y] at upper
  exact ⟨⟨trivial,casts _ (List.mem_range.mpr (by omega))⟩,
    ⟨trivial,casts _ (List.mem_range.mpr (by omega))⟩,ord,upper⟩

theorem arg_room (facts : Holds ρ (q.arg r))
    (pre : (required (q.cursor.root r) (q.k+9+2*r)).eval ρ 0) : Ranges q ρ r := by
  obtain ⟨⟨a,word⟩,⟨b,_⟩,_,upper⟩ := Cross.bounds_iff.mp facts
  have ord := (Cross.required_iff word.1 upper).mp pre
  rw [a,b] at ord
  rw [b] at upper
  exact ⟨ord,upper⟩

theorem ranges_necessary (casts : q.Casts h)
    (pre : Space (q.k+6) fun τ => Holds τ hs ∧ LengthsAt q τ ∧ τ.ints 4 = 0 ∧ Indices q h 6 τ)
    (valid : Valid (q.ranges vs hs)) : Fits q h := by
  obtain ⟨τ,⟨ctx,len,x,idx⟩,lay,opt⟩ := pre (probe q h) (fun _ => some 0)
  obtain ⟨start,slots⟩ := Multi.fills_append.mp lay
  have z := (fills_cons.mp (fills_cons.mp (fills_cons.mp start).2).2).1.1
  have yes := granted (q := q) x z (opt _ (by omega)) (opt _ (by omega))
  have alias (j : Nat) (lt : j < 6) : τ.ints (q.k+9+j) = offset q h j :=
    (slots j {number := offset q h j} (by simp [lt])).1
  simp only [Shape.ranges,ArrayCall.valid_append,valid_cons,valid_nil,and_true] at valid
  obtain ⟨⟨⟨one,two⟩,three⟩,na,nb,nc⟩ := valid
  have init := holds_append.mpr ⟨ctx,yes⟩
  have a := arg_bound one init idx casts alias (by decide)
  have ready := holds_append.mpr ⟨init,a⟩
  have b := arg_bound two ready idx casts alias (by decide)
  have prior := holds_append.mpr ⟨ready,b⟩
  have c := arg_bound three prior idx casts alias (by decide)
  have all := holds_append.mpr ⟨prior,c⟩
  exact (fits_iff casts).mpr ⟨(ranges_iff idx len (by decide : 0 < 3)).mp (arg_room a (na τ all)),
    (ranges_iff idx len (by decide : 1 < 3)).mp (arg_room b (nb τ all)),
    (ranges_iff idx len (by decide : 2 < 3)).mp (arg_room c (nc τ all))⟩

end Makoto.S1.SignedTree
