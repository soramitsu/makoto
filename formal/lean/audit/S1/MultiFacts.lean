import MultiGoals

/-! Follow both arrays through each update and each conditional join.
A guard selects the same edge for both roots. -/
namespace Makoto.S1.Multi
open Projection
open Cross (Vars Facts test lengthEq array less asNum dec rank)

variable {ρ : Env} {n m i r f dst new old cap : Nat} {hs : Facts} {s : Cursor} {c : Code}
  {rev : Bool} {fixed : Option Nat}

def Same (ρ : Env) (a b : Nat) :=
  ρ.lists a = ρ.lists b ∧ ρ.lists (a+1) = ρ.lists (b+1)

def Lengths (ρ : Env) (n m r : Nat) :=
  (ρ.lists r).length = n ∧ (ρ.lists (r+1)).length = m

theorem Same.lengths (eq : Same ρ dst r) (h : Lengths ρ n m r) : Lengths ρ n m dst := by
  unfold Lengths
  rwa [eq.1,eq.2]

theorem join_iff : Holds ρ (join f old new dst hs) ↔
    (ρ.flags f = true → Holds ρ hs ∧ Same ρ dst new) ∧
    (ρ.flags f = false → Same ρ dst old) := by
  simp only [join,holds_append,Cross.join_iff,holds_cons,holds_nil,test,E.eval,Same]
  cases ρ.flags f <;> simp [and_assoc]

theorem join_lengths (before : Lengths ρ n m old)
    (after : Holds ρ hs → Lengths ρ n m new)
    (h : Holds ρ (join f old new dst hs)) : Lengths ρ n m dst := by
  cases e : ρ.flags f with
  | false => exact ((join_iff.mp h).2 e).lengths before
  | true =>
    obtain ⟨hyps,eq⟩ := (join_iff.mp h).1 e
    exact eq.lengths (after hyps)

theorem check_iff {e : E .int} :
    (check r e).eval ρ 0 ↔ e.eval ρ 0 < (↑(ρ.lists r).length : Int) := by rfl

theorem index_iff {e : E .int} :
    Holds ρ (index r i e) ↔ (ρ.ints i = e.eval ρ 0 ∧ Word 64 (ρ.ints i)) ∧
      ρ.ints i < ↑(ρ.lists r).length := by
  rw [index,holds_append,Cross.asNum_iff,Cross.holds_one,check_iff]
  rfl

theorem single_iff :
    Holds ρ (s.single i rev fixed).facts ↔
      (Holds ρ (index (rootAt s.root rev) s.base (arg i fixed)) ∧
       Holds ρ (index (rootAt s.root (!rev)) (s.base+1) (.iv i))) ∧
      Word 8 (ρ.ints (s.base+2)) ∧ Word 8 (ρ.ints (s.base+3)) ∧
      ρ.lists (rootAt (s.base+4) rev) =
        V2.list_set (ρ.lists (rootAt s.root rev)) (ρ.ints s.base) (ρ.ints (s.base+2)) ∧
      ρ.lists (rootAt (s.base+4) (!rev)) =
        V2.list_set (ρ.lists (rootAt s.root (!rev))) (ρ.ints (s.base+1)) (ρ.ints (s.base+3)) := by
  simp only [Cursor.single,holds_append,holds_cons,holds_nil,and_true,word_iff,update,E.eval]

theorem set_length (xs : List Int) (j x : Int) :
    (V2.list_set xs j x).length = xs.length := by
  unfold V2.list_set Makoto.Seq.update
  split <;> simp

theorem single_lengths (before : Lengths ρ n m s.root)
    (h : Holds ρ (s.single i rev fixed).facts) :
    Lengths ρ n m (s.single i rev fixed).next.root := by
  obtain ⟨_,_,_,a,b⟩ := single_iff.mp h
  cases rev <;> simp [rootAt] at a b <;>
    simpa only [Cursor.single,Lengths,a,b,set_length] using before

theorem Code.lengths (before : Lengths ρ n m s.root)
    (h : Holds ρ (c.gen i s).facts) : Lengths ρ n m (c.gen i s).next.root := by
  induction c generalizing s with
  | done => exact before
  | call rev fixed more ih =>
    obtain ⟨first,rest⟩ := holds_append.mp h
    exact ih (single_lengths before first) rest
  | guard cap yes more inside ih =>
    obtain ⟨arm,rest⟩ := holds_append.mp h
    have after := join_lengths before (inside (s := s.enter) before) (holds_append.mp arm).2
    exact ih (s := (s.choose i cap (yes.gen i s.enter)).next) after rest

def Ready (n m i r : Nat) (hs : Facts) :=
  ∀ ρ, Holds ρ hs → Lengths ρ n m r ∧ ρ.ints i < ↑n ∧ ρ.ints i < ↑m

theorem single_valid {vs : Vars}
    (fits : (match fixed with
      | none => true
      | some z => decide (z < if rev then m else n)) = true)
    (pre : Ready n m i s.root hs) : Valid ((s.single i rev fixed).emit vs hs) := by
  refine valid_cons.mpr ⟨?_,valid_cons.mpr ⟨?_,valid_nil⟩⟩
  · intro ρ h
    obtain ⟨⟨p,q⟩,a,b⟩ := pre ρ h
    apply check_iff.mpr
    cases rev <;> cases fixed <;>
      simp [rootAt,arg,E.eval,p,q] at fits ⊢ <;> assumption
  · intro ρ h
    obtain ⟨⟨p,q⟩,a,b⟩ := pre ρ (holds_append.mp h).1
    apply check_iff.mpr
    cases rev <;> simp [rootAt,E.eval,p,q,a,b]

theorem Code.sufficient {vs : Vars}
    (fits : c.fits n m = true) (pre : Ready n m i s.root hs) :
    Valid ((c.gen i s).emit vs hs) := by
  induction c generalizing s vs hs with
  | done => exact valid_nil
  | call rev fixed more ih =>
    obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp fits
    refine ArrayCall.valid_append.mpr ⟨single_valid here pre,ih rest ?_⟩
    intro ρ h
    obtain ⟨before,after⟩ := holds_append.mp h
    obtain ⟨len,small⟩ := pre ρ before
    exact ⟨single_lengths len after,small⟩
  | guard cap yes more inside ih =>
    obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp fits
    refine ArrayCall.valid_append.mpr ⟨inside (s := s.enter) here ?_,ih rest ?_⟩
    · exact fun ρ h => pre ρ (holds_append.mp h).1
    intro ρ h
    obtain ⟨before,after⟩ := holds_append.mp h
    obtain ⟨len,small⟩ := pre ρ before
    exact ⟨join_lengths len (Code.lengths (s := s.enter) (c := yes) (i := i) len)
      (holds_append.mp after).2,small⟩

end Makoto.S1.Multi
