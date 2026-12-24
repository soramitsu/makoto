import BorrowCertRows
import BorrowIndexLinks

/-! Profile /4 can emit a constant negative row after simplifying a goal.
In these leaves, the receipt authenticates the replay but does not itself
establish the source reduction. The fixed propositions below use the actual
premises in the original declarations, and each numeric side condition is
checked before the constant matrix may be used. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates
open NativeProof EvidenceReplay FieldSlice
open Demo Windows

def collapsed (s : EvidenceSource.Selector) (width : Nat) (ready : Bool) : Leaf :=
  ⟨s,ready,width,[[TranslateRoots.sentinel]]⟩

def aPos := collapsed .direct 4 true
def dPos := collapsed .direct 5 true
def firstLower := collapsed .direct 0 (decide ((0 : Int) ≤ 2))
def firstUpper := collapsed .bounds 0 (decide ((2 : Int) ≤ 6))
def within := collapsed .bounds 0 (decide ((2 : Int) < 6))
def nextLower := collapsed .direct 3 (decide ((0 : Int) ≤ 2))
def nextUpper := collapsed .bounds 0 (decide ((2 : Int) ≤ 6))
def firstWrite := collapsed .bounds 0 (decide ((0 : Int) < 6))
def finalWrite (k : Nat) := collapsed .congruence 0 (decide ((k : Int) < 6))
def readBack := collapsed .congruence 0 (decide ((2 : Int) < 6))
def initial := collapsed .bounds 0 (decide ((1 : Int) < 2))

structure Bundle (α : Type) where
  g1 : α
  g2 : α
  g3 : α
  g4 : α
  g5 : α
  g6 : α
  g7 : α
  g8 : α
  g9 : α
  g10 : α
  g11 : α
  g12 : α
  g13 : α
  g14 : α
  g15 : α
  g16 : α

/-- Every file is checked in its own position, with independently supplied
profile, base digest, obligation id and original proposition digest. -/
structure Issued (k : Nat) (e : Bundle Expected) (b : Bundle Bytes) : Prop where
  one : replay aPos e.g1 b.g1 = some ()
  two : replay dPos e.g2 b.g2 = some ()
  three : replay firstLower e.g3 b.g3 = some ()
  four : replay firstUpper e.g4 b.g4 = some ()
  five : replay within e.g5 b.g5 = some ()
  six : replay nextLower e.g6 b.g6 = some ()
  seven : replay nextUpper e.g7 b.g7 = some ()
  eight : replay fan e.g8 b.g8 = some ()
  nine : Receipt.replay false kernel e.g9 b.g9 = some ()
  ten : Receipt.replay true kernel e.g10 b.g10 = some ()
  eleven : replay firstWrite e.g11 b.g11 = some ()
  twelve : replay (finalWrite k) e.g12 b.g12 = some ()
  thirteen : replay readBack e.g13 b.g13 = some ()
  fourteen : replay initial e.g14 b.g14 = some ()
  fifteen : replay empty e.g15 b.g15 = some ()
  sixteen : replay same e.g16 b.g16 = some ()

variable {k : Nat} {e : Bundle Expected} {b : Bundle Bytes}

theorem checked (issued : Issued k e b) : Claims.Obligations k := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,fanDisjoint issued.eight,firstSlice issued.nine,
    secondSlice issued.ten,?_,?_,?_,?_,dispatchBound issued.fifteen,dispatchDisjoint issued.sixteen⟩
  · intro _ _ _ _ _ _ _ _ h5 _
    exact h5
  · intro _ _ _ _ _ _ _ _ _ _ h6 _ _ _
    exact h6
  · intro _ _
    exact of_decide_eq_true (side issued.three)
  · intro _ h1
    rw [h1.1.1.1]
    exact of_decide_eq_true (side issued.four)
  · intro _ _ _ h1 _ _ _ _ _ _
    rw [h1.1.1.1]
    exact of_decide_eq_true (side issued.five)
  · unfold Claims.goal6
    intros
    exact of_decide_eq_true (side issued.six)
  · intro _ _ _ _ h1 _ _ _ _ _ _ _ _ _
    rw [h1.2.1.1]
    exact of_decide_eq_true (side issued.seven)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ h8
    rw [h8.2.1.1]
    exact of_decide_eq_true (side issued.eleven)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h16 h17
    rw [h17,h16.2.1.1]
    exact of_decide_eq_true (side issued.twelve)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h16 h17 _ _ _
    rw [h17,h16.1.1.1]
    exact of_decide_eq_true (side issued.thirteen)
  · intro _ h1
    rw [h1.1]
    exact of_decide_eq_true (side issued.fourteen)

theorem outside (large : 6 ≤ k) : ¬ Issued k e b := by
  intro issued
  exact Nat.not_lt_of_ge large (Claims.necessary (checked issued))

theorem destinationRefused (large : 6 ≤ k) (identity : Expected) (raw : Bytes) :
    replay (finalWrite k) identity raw = none := by
  cases ran : replay (finalWrite k) identity raw with
  | none => rfl
  | some u =>
    cases u
    have small : (k : Int) < 6 := of_decide_eq_true (side ran)
    omega

/-- The observed Core and the original obligation inventory are matched to
the same destination. Quantification over byte bundles leaves the mechanics
of obtaining their digests outside this replay theorem. -/
def Sound (raw : CoreBytes.Bytes) (k : Nat) :=
  Claims.Obligations k ∧ Agreement raw (Claims.Obligations k) k ∧
  Accepts (atIndex k) ∧ AllGoals (program (atIndex k)) ∧ Entire (atIndex k)

theorem sound {raw : CoreBytes.Bytes} (observed : Received raw (series k))
    (issued : Issued k e b) : Sound raw k := by
  have all := checked issued
  obtain ⟨gate,goals,execution⟩ := equivalent k
  exact ⟨all,agreement observed rfl,gate.mp all,goals.mp all,execution.mp all⟩

end Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates
