import DataErasedCurrencyWriter

/-! Discharge the two append laws directly on the produced prefix.
    The model computes the quotient on the shorter prefix, including
    the empty one, and appends a single digit. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Currency
open Schema Formatter
open Little (Bytes cell)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
attribute [local instance] money

variable {xs : Bytes} {k n : Int} {p : Program} {ρ : Valuation}

theorem Written.digit (ok : Written xs k n) : Digit (cell xs k) := by
  rw [ok.last]
  simp [Digit]
  omega

theorem Written.append (ok : Written xs k n) : Digits xs 0 (k+1) := by
  have pos := ok.lo
  have fit := ok.hi
  refine .inr ⟨⟨by omega,by omega⟩,fun i h => ?_⟩
  by_cases atLast : i = k
  · rw [atLast]
    exact ok.digit
  rcases ok.before with zero | ⟨_,digits⟩
  · omega
  exact digits i (by omega)

theorem Written.step (ok : Written xs k n) :
    decode xs 0 (k+1) = decode xs 0 k*10 + ((cell xs k).num-48) := by
  have pos := ok.lo
  have fit := ok.hi
  rw [decode,if_neg (by omega),if_neg (by omega),Int.add_sub_cancel]

theorem Written.value (ok : Written xs k n) : decode xs 0 (k+1) = n := by
  rw [ok.step,ok.quotient,ok.last,Image.numInt]
  omega

def writer (v : Nat → Term) : List Rule :=
  let k := v 3
  let s := v 13
  let atLast := Formatter.read s k
  let bounded := (Term.int 0).le (.int 0)
  let fits := (bounded.and ((Term.int 0).le k)).and (k.lt (.len s))
  let length := plus k 1
  let next := Formatter.decimal s length
  let extend := Term.bin .add (.bin .mul (Formatter.decimal s k) (.int 10)) (minus atLast 48)
  [⟨⟨context v,digit atLast,[]⟩,by
      intro p ρ _ facts
      exact isDigit.mpr (produced facts).digit⟩,
   ⟨⟨context v,fits.and (digitsIn s k),[]⟩,by
      intro p ρ _ facts
      have ok := produced facts
      exact ⟨⟨⟨Int.le_refl _,ok.lo⟩,ok.hi⟩,hasDigits.mpr ok.before⟩⟩,
   ⟨⟨context v,digitsIn s length,[]⟩,by
      intro p ρ _ facts
      exact hasDigits.mpr (produced facts).append⟩,
   ⟨⟨context v,next.eq extend,[]⟩,by
      intro p ρ _ facts
      exact congrArg Image.int (produced facts).step⟩,
   ⟨⟨context v,(Formatter.decimal s (v 1)).eq (v 2),[v 2]⟩,by
      intro p ρ inputs facts
      obtain ⟨n,eq⟩ := inputs (v 2) (.head _)
      have endAt := facts ((v 3).eq (minus (v 1) 1)) (.tail _ (.tail _ (.head _)))
      have value := (produced (v := v) facts).value
      simp [minus,numeric] at endAt
      rw [endAt,Image.numInt,Int.sub_add_cancel,eq,Image.numInt] at value
      exact (congrArg Image.int value).trans eq.symm⟩]

def point (v : Nat → Term) : Rule :=
  let s := v 24
  let w := v 6
  let evidence := s.eq (fields (v 23) (plus w 3)) :: updates v
  ⟨⟨evidence,.bin .or (w.eq (.len s)) (.not (digit (Formatter.read s w))),[]⟩,by
    intro p ρ _ facts
    right
    intro bad
    have seen := isDigit.mp bad
    dsimp +zetaDelta at seen
    rw [pointer,(actual (v := v) facts).1] at seen
    simp [Digit] at seen⟩

def digitsCheck (g : Obligation) :=
  let v := Interleaved.Table.Shapes.slot g
  (point v :: recur v :: steps (v 2) ++ writer v).any fun q => q.val.applies g

theorem checked {g : Obligation} (ok : digitsCheck g = true) : g.Valid p := by
  obtain ⟨q,_,yes⟩ := List.any_eq_true.mp ok
  exact Interleaved.Table.Shapes.Pattern.sound q.property yes

#print axioms Written.digit
#print axioms Written.append
#print axioms Written.step
#print axioms Written.value
#print axioms checked
end Makoto.S1.Raw.Full.Goal.Erased.Currency
