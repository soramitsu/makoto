import DataErasedVarintScanned

/-! Nonnegative digits make a left extension of a Horner evaluation
    at least as large. The proof uses the actual slice byte domain. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Fold
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192
attribute [local instance] wire

def domain (s : Term) :=
  let i := Term.var (.bound 0)
  let group := ((Term.int 0).le i).imp ((i.lt (.len s)).imp (Encode.octet (Little.get s i)))
  ((Term.int 0).le (.len s)).and (((Term.len s).le (.int 18446744073709551615)).and
    (.all 0 .MathInt group))

def Nonneg (s : Bytes) := ∀ i : Int, 0 ≤ i → i < s.length → 0 ≤ (low (cell s i)).num

variable {g : Obligation} {p : Program} {ρ : Valuation} {j : Nat}
    {s : Bytes} {a b k : Int}

theorem lowNonneg {d : Image} (h : 0 ≤ d.num) : 0 ≤ (low d).num := by
  unfold low
  split
  · rw [Image.numInt]; omega
  · exact h

theorem positive (ok : (domain (localSlot g j)).holds p ρ) :
    Nonneg ((localSlot g j).val p ρ).children := by
  have free (d : Image) :
      (localSlot g j).val p (ρ.with (.bound 0) d) = (localSlot g j).val p ρ := by
    unfold localSlot Interleaved.Table.Shapes.slot
    cases g.binders[j]? <;> rfl
  simp only [domain,Term.holdsAnd,Term.holdsAll,Term.imp,Term.holdsImp,Term.holdsLe,
    Term.holdsLt,Term.valLen,Term.valInt,Image.numInt,Term.valVar,Valuation.same,
    Encode.octet,Little.unsigned,atIndex,free] at ok
  intro i lo hi
  exact lowNonneg (ok.2.2 (.int i) .math lo hi).1

theorem next (start : 0 ≤ a) (before : a < b) (fits : b ≤ s.length) :
    eval s a b 0 = (low (cell s a)).num + 128 * eval s (a+1) b 0 := by
  rw [eval,if_neg (by omega),if_neg (by omega)]

theorem nonnegative {a : Int} (well : Nonneg s)
    (start : 0 ≤ a) (range : a ≤ b) (fits : b ≤ s.length) : 0 ≤ eval s a b 0 := by
  by_cases done : a = b
  · rw [eval,if_pos (by omega)]
    omega
  rw [next start (by omega) fits]
  have high := nonnegative (a := a+1) well (by omega) (by omega) fits
  have low := well a start (by omega)
  omega
termination_by (b-a).toNat
decreasing_by omega

theorem mono {a : Int} (well : Nonneg s) (start : 0 ≤ a) (before : a ≤ k)
    (range : k ≤ b) (fits : b ≤ s.length) : eval s k b 0 ≤ eval s a b 0 := by
  by_cases done : a = k
  · rw [done]
    omega
  rw [next start (by omega) fits]
  have high := nonnegative (a := a+1) well (by omega) (by omega) fits
  have low := well a start (by omega)
  have smaller := mono (a := a+1) well (by omega) (by omega) range fits
  omega
termination_by (k-a).toNat
decreasing_by omega

def start (v : Nat → Term) := ((v 1).le (v 2)).and ((v 2).lt (.len (v 0)))
def endAt (v : Nat → Term) := plus (v 2) 1
def interval (v : Nat → Term) (j : Nat) := ((v 3).le (v j)).and ((v j).le (endAt v))
def saved (v : Nat → Term) := (v 3).eq (v 1)
def pos (v : Nat → Term) := (v 1).eq (v 3)
def sum (v : Nat → Term) (j : Nat) := read0 (v 0) (v j) (endAt v)
def bump (v : Nat → Term) := Scan.test (v 8) (.bin .gt (v 7) (v 3))
def down (v : Nat → Term) :=
  [start v,interval v 7,pos v,Little.word (v 3),Little.word (v 7),bump v,Scan.yes (v 8),(v 9).eq (v 7)]
def changed (v : Nat → Term) :=
  (v 10).eq (last (v 9)) :: (v 11).eq (v 10) :: down v

def prefixBounds (v : Nat → Term) :=
  ((((Term.int 0).le (v 3)).and ((v 3).le (v 11))).and ((v 11).le (endAt v))).and
    ((endAt v).le (.len (v 0)))
def order (v : Nat → Term) := Term.bin .ge (sum v 3) (sum v 11)

#print axioms positive
#print axioms nonnegative
#print axioms mono
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Fold
