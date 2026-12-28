import HostSearchRecipe

/-! Range checks and the midpoint of a nonempty half-open search interval. -/
namespace Makoto.S1.Raw.Full.Goal.Search
open Schema ArrayRecipe
set_option autoImplicit false
set_option maxHeartbeats 2000000

def sortedBounds (x y : Term) := Term.bin .and (le x y) (le y list.len)
def loFact (x : Term) := Term.all 11 mint (.bin .imp (between (.int 0) (b 11) x)
  (lt (get list (b 11)) key))
def hiFact (x : Term) := Term.all 13 mint (.bin .imp (between x (b 13) list.len)
  (.bin .gt (get list (b 13)) key))
def guardTest := eq (v 6 bool) (.test false (lt (u 4) (u 5)))
def diff (x y : Term) := Term.bin .sub y x
def middle := [within (u 4),within (u 5),sortedBounds (u 4) (u 5),
  guardTest,eq (v 6 bool) Term.yes,eq (u 7) (diff (u 4) (u 5)),
  eq (u 8) (.bin .div (u 7) (.int 2))]
def mid := Term.bin .add (u 4) (u 8)
def advance := Term.bin .add (u 9) (.int 1)
def start := [eq (u 2) (.int 0),eq (u 3) list.len]

theorem num (i : Int) : (Image.int i).num = i := rfl
theorem isTrue (P : Prop) : judged P = Image.bool true ↔ P := judgedYes
theorem isFalse (P : Prop) : judged P = Image.bool false ↔ ¬P := by
  simp [judged,Image.bool]

theorem allInt [Meaning] {p : Schema.Program} {ρ : Valuation} {i : Nat} {a : Term} :
    (Term.all i mint a).holds p ρ ↔ ∀ n : Int, a.holds p (ρ.with (.bound i) (.int n)) := by
  rw [Term.holdsAll]
  exact ⟨fun h n => h _ .math,by intro h d hd; cases hd; exact h _⟩

attribute [local simp] lt le pos eq endpoint within sortedBounds between num
attribute [local simp] v u b key list isTrue isFalse

abbrev arr (ρ : Valuation) := ρ (.free 0 bytes)
abbrev target (ρ : Valuation) := ρ (.free 1 u32)
abbrev room (ρ : Valuation) := (arr ρ).children.length

theorem sortedHold [Meaning] {p : Schema.Program} {ρ : Valuation} {x : Term}
    (model : Exact) : (ordered x).holds p ρ ↔ Ordered (x.val p ρ) := by
  rw [ordered,Term.holdsApp,Term.valCons,Term.valNil]
  exact model _

theorem lessHold [Meaning] {p : Schema.Program} {ρ : Valuation} {k : Nat} :
    (loFact (u k)).holds p ρ ↔ ∀ i : Int, 0 ≤ i → i < (ρ (.free k usize)).num →
      (elem (arr ρ) i).num < (target ρ).num := by
  rw [loFact,allInt]
  simp [get,Valuation.with]
  rfl

theorem greaterHold [Meaning] {p : Schema.Program} {ρ : Valuation} {k : Nat} :
    (hiFact (u k)).holds p ρ ↔ ∀ i : Int, (ρ (.free k usize)).num ≤ i → i < room ρ →
      (target ρ).num < (elem (arr ρ) i).num := by
  rw [hiFact,allInt]
  simp [get,Valuation.with]
  rfl

def initial : List Rule := [
  simple [within (u 3),lt (u 3) list.len] (endpoint (u 3)) (by
    intro _ p ρ h; simp at h ⊢; omega),
  here (endpoint (v 3 mint)),
  simple start (sortedBounds (u 2) (u 3)) (by
    intro _ p ρ h
    simp [start] at h ⊢
    rw [h.1,h.2]
    simp),
  simple [eq (u 2) (.int 0),between (.int 0) (v 4 mint) (u 2)] (endpoint (v 4 mint)) (by
    intro _ p ρ h; simp at h ⊢; simp [h.1] at h; omega),
  simple [eq (u 2) (.int 0)] (loFact (u 2)) (by
    intro _ p ρ h
    rw [loFact,allInt]
    intro i
    simp at h
    simp [Valuation.with,h]; omega),
  simple [eq (u 3) list.len,between (u 3) (v 4 mint) list.len] (endpoint (v 4 mint)) (by
    intro _ p ρ h; simp at h ⊢; simp [h.1] at h; omega),
  simple [eq (u 3) list.len] (hiFact (u 3)) (by
    intro _ p ρ h
    rw [hiFact,allInt]
    intro i
    simp at h
    simp [Valuation.with,h]; omega),
  simple [sortedBounds (u 4) (u 5),between (.int 0) (v 6 mint) (u 4)] (endpoint (v 6 mint)) (by
    intro _ p ρ h; simp at h ⊢; omega),
  simple [within (u 5),between (u 5) (v 6 mint) list.len] (endpoint (v 6 mint)) (by
    intro _ p ρ h; simp at h ⊢; omega)]

def size (ρ : Valuation) (j : Nat) : Int := (ρ (.free j usize)).num
def length (ρ : Valuation) : Int := (ρ (.free 0 bytes)).children.length

theorem middleBound [Meaning] {p : Schema.Program} {ρ : Valuation} (h : Given p ρ middle) :
    0 ≤ size ρ 4 ∧ size ρ 4 ≤ size ρ 4 + size ρ 8 ∧ size ρ 4 + size ρ 8 < size ρ 5 ∧
    size ρ 5 ≤ length ρ ∧ size ρ 5 ≤ 18446744073709551615 := by
  simp [middle,guardTest,Term.yes,diff,numeric] at h
  obtain ⟨lo,hi,bounds,cond,on,width,half⟩ := h
  have yes := (isTrue _).mp (cond.symm.trans on)
  unfold size length
  rw [half,width,num,num]
  omega

theorem pivot [Meaning] {p : Schema.Program} {ρ : Valuation} (h : Given p ρ middle)
    (atMid : (eq (u 9) mid).holds p ρ) :
    0 ≤ size ρ 4 ∧ size ρ 4 ≤ size ρ 9 ∧ size ρ 9 < size ρ 5 ∧
    size ρ 5 ≤ length ρ ∧ size ρ 5 ≤ 18446744073709551615 := by
  have k := middleBound h
  simp [mid,numeric] at atMid
  unfold size at *
  rw [atMid,num]
  exact k

def arithmetic : List Rule := [
  simple [within (u 4),within (u 5),sortedBounds (u 4) (u 5)] (within (diff (u 4) (u 5))) (by
    intro _ p ρ h; simp [diff,numeric] at h ⊢; omega),
  simple [] (.bin .ne (.int 2) (.int 0)) (by intro _ _ _ _; simp [Image.int]),
  simple middle (within mid) (by
    intro _ p ρ h
    have k := middleBound h
    unfold size at k
    simp [mid,numeric]
    omega),
  simple (eq (u 9) mid :: middle) (lt (u 9) list.len) (by
    intro _ p ρ h
    rw [givenCons] at h
    have k := pivot h.2 h.1
    unfold size length at k
    simp
    omega),
  simple (eq (u 9) mid :: middle) (within advance) (by
    intro _ p ρ h
    rw [givenCons] at h
    have k := pivot h.2 h.1
    unfold size at k
    simp [advance,numeric]
    omega)]

end Makoto.S1.Raw.Full.Goal.Search
