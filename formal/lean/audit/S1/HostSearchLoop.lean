import HostSearchIndex

/-! Each back edge discards the midpoint. Order extends the appropriate
    exclusion interval, including when the input contains duplicates. -/
namespace Makoto.S1.Raw.Full.Goal.Search
open Schema ArrayRecipe
set_option autoImplicit false
set_option maxHeartbeats 2000000

def lessTest := eq (v 12 bool) (.test false (lt (v 11 u32) key))
def moreTest := eq (v 15 bool) (.test false (.bin .gt (v 11 u32) key))
def yes (k : Nat) := eq (v k bool) Term.yes
def no (k : Nat) := eq (v k bool) Term.no
def imp (x y : Term) := Term.bin .imp x y
def load := eq (v 11 u32) (get list (u 10))
def moves := eq (u 10) (u 9) :: load :: lessTest :: (.bin .or (yes 12) (no 12)) ::
  imp (yes 12) (eq (u 13) advance) :: imp (yes 12) (eq (u 14) (u 13)) ::
  imp (no 12) moreTest :: imp (no 12) (yes 15) :: imp (no 12) (imp (yes 15) (eq (u 16) (u 9))) ::
  imp (yes 12) (eq (u 18) (u 14)) :: imp (no 12) (eq (u 18) (u 4)) ::
  imp (yes 12) (eq (u 19) (u 5)) :: imp (no 12) (eq (u 19) (u 16)) :: eq (u 9) mid :: middle

attribute [local simp] lt le eq v u list key num imp yes no Term.yes Term.no

variable [Meaning] {p : Schema.Program} {ρ : Valuation}

theorem transition (h : Given p ρ moves) :
    (0 ≤ size ρ 4 ∧ size ρ 4 ≤ size ρ 9 ∧ size ρ 9 < size ρ 5 ∧ size ρ 5 ≤ length ρ) ∧
    ((size ρ 18 = size ρ 9 + 1 ∧ size ρ 19 = size ρ 5 ∧
      (elem (arr ρ) (size ρ 9)).num < (target ρ).num) ∨
     (size ρ 18 = size ρ 4 ∧ size ρ 19 = size ρ 9 ∧
       (target ρ).num < (elem (arr ρ) (size ρ 9)).num)) := by
  simp only [moves,givenCons] at h
  obtain ⟨atNine,read,ltTest,cases12,yes13,yes14,gtTest,yes15,yes16,lo1,lo2,hi1,hi2,m,base⟩ := h
  obtain ⟨pos,low,high,stop,_⟩ := pivot base m
  refine ⟨⟨pos,low,high,stop⟩,?_⟩
  simp [get,load,lessTest,moreTest,advance,numeric] at atNine read ltTest cases12 yes13 yes14 gtTest yes15 yes16 lo1 lo2 hi1 hi2
  rcases cases12 with a|a
  · left
    have branch := (isTrue _).mp (ltTest.symm.trans a)
    rw [read,atNine] at branch
    unfold size
    rw [lo1 a,yes14 a,yes13 a,hi1 a,num]
    exact ⟨rfl,rfl,branch⟩
  · right
    have branch := (isTrue _).mp ((gtTest a).symm.trans (yes15 a))
    rw [read,atNine] at branch
    unfold size
    rw [lo2 a,hi2 a,yes16 a (yes15 a)]
    exact ⟨rfl,rfl,branch⟩

theorem smaller (h : Given p ρ moves) :
    0 ≤ size ρ 18 ∧ size ρ 18 ≤ size ρ 19 ∧ size ρ 19 ≤ length ρ ∧
    0 ≤ size ρ 5 - size ρ 4 ∧ size ρ 19 - size ρ 18 < size ρ 5 - size ρ 4 := by
  have proof := transition h
  omega

def loopRows : List Rule := [
  simple moves (sortedBounds (u 18) (u 19)) (by
    intro _ p ρ h
    have k := smaller h
    exact ⟨k.2.1,k.2.2.1⟩),
  simple (between (.int 0) (v 20 mint) (u 18) :: moves) (endpoint (v 20 mint)) (by
    intro _ p ρ h
    rw [givenCons] at h
    have k := smaller h.2
    unfold size length at k
    have k' := h.1
    simp [between,endpoint,pos] at k' ⊢
    omega),
  ⟨ordered list :: loFact (u 4) :: moves,loFact (u 18),[],by
    intro _ p ρ model _ h
    rw [givenCons,givenCons,sortedHold model,lessHold] at h
    obtain ⟨sorted,old,step⟩ := h
    have run := transition step
    rw [lessHold]
    intro i lo hi
    change i < size ρ 18 at hi
    by_cases e : i < size ρ 4
    · exact old i lo e
    rcases run with ⟨bounds,⟨r,_,lt⟩|⟨r,_,_⟩⟩
    · change Ordered (arr ρ) at sorted
      change _ ∧ _ ∧ _ ∧ size ρ 5 ≤ ((arr ρ).children.length : Int) at bounds
      exact Int.lt_of_le_of_lt (sorted i lo (by omega) (size ρ 9) (by omega) (by omega)) lt
    · omega⟩,
  simple (between (u 19) (v 20 mint) list.len :: moves) (endpoint (v 20 mint)) (by
    intro _ p ρ h
    rw [givenCons] at h
    have k := smaller h.2
    unfold size length at k
    have k' := h.1
    simp [between,endpoint,pos] at k' ⊢
    omega),
  ⟨ordered list :: hiFact (u 5) :: moves,hiFact (u 19),[],by
    intro _ p ρ model _ h
    rw [givenCons,givenCons,sortedHold model,greaterHold] at h
    obtain ⟨sorted,old,step⟩ := h
    have run := transition step
    rw [greaterHold]
    intro i lo hi
    change size ρ 19 ≤ i at lo
    rcases run with ⟨bounds,⟨_,r,_⟩|⟨_,r,lt⟩⟩
    · rw [r] at lo; exact old i lo hi
    · change Ordered (arr ρ) at sorted
      change _ ∧ _ ∧ _ ∧ size ρ 5 ≤ ((arr ρ).children.length : Int) at bounds
      exact Int.lt_of_lt_of_le lt (sorted (size ρ 9) (by omega) (by omega) i (by omega) hi)⟩,
  simple moves (.bin .and (pos (diff (u 4) (u 5))) (lt (diff (u 18) (u 19)) (diff (u 4) (u 5)))) (by
    intro _ p ρ h
    exact (smaller h).2.2.2)]

end Makoto.S1.Raw.Full.Goal.Search
