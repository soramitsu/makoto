import DataErasedLittle

/-! A local interpretation of the two equations used by the writer.
    For malformed accumulators, the base case preserves the supplied
    image just as the source expression does. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Little
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def result (s a b t : Image) : Image :=
  if b.num ≤ a.num ∨ a.num < 0 ∨ s.children.length < b.num then t
  else .int (value s.children a.num b.num t.num)

noncomputable abbrev words : Meaning where
  value
    | 3,[s,a,b,t] => result s a b t
    | 12,[s,r,a,b] => judged (Wrote s.children r.children a.num b.num)
    | _,_ => .unit
  truth
    | 12,[s,r,a,b] => Wrote s.children r.children a.num b.num
    | 3,[s,a,b,t] => (result s a b t).yes
    | _,_ => False

attribute [local instance] words

def call (i : Nat) (s a b t : Term) : Term := .app i (.cons s (.cons a (.cons b (.cons t .nil))))
abbrev read := call 3
abbrev wrote := call 12
abbrev get := Term.get (.Int .U8)
abbrev add := Term.bin .add
abbrev mul := Term.bin .mul

theorem resultNum (s a b t : Image) :
    (result s a b t).num = value s.children a.num b.num t.num := by
  unfold result
  split
  · rename_i bad
    rw [value]
    split
    · rfl
    · rw [if_pos (by omega)]
  · rfl

theorem resultInt (s a b : Image) (t : Int) :
    result s a b (.int t) = .int (value s.children a.num b.num t) := by
  unfold result
  split
  · rename_i bad
    rw [value]
    split
    · rfl
    · rw [if_pos (by omega)]
  · rfl

variable {p : Program} {ρ : Valuation} {s a b r t : Term} {k : Int}

theorem readVal : (read s a b t).val p ρ =
    result (s.val p ρ) (a.val p ρ) (b.val p ρ) (t.val p ρ) := rfl

theorem readInt : (read s a b (.int k)).val p ρ =
    .int (value (s.val p ρ).children (a.val p ρ).num (b.val p ρ).num k) :=
  resultInt _ _ _ _

theorem wroteHolds : (wrote s r a b).holds p ρ ↔
    Wrote (s.val p ρ).children (r.val p ρ).children (a.val p ρ).num (b.val p ρ).num := Iff.rfl

theorem byte : (get s a).val p ρ = cell (s.val p ρ).children (a.val p ρ).num := rfl

def equation (s a b t : Term) : Term :=
  .ite (b.le a) t (.ite (.bin .or (a.lt (.int 0)) (.bin .gt b (.len s))) t
    (add (get s a) (mul (.int 256) (read s (add a (.int 1)) b t))))

theorem equationVal : (equation s a b t).val p ρ = (read s a b t).val p ρ := by
  simp only [equation,Term.valIte,Term.holdsLe,Term.holdsOr,Term.holdsLt,Term.holdsGt,
    Term.valLen,Term.valInt,Image.numInt,readVal,byte,add,mul,Term.valBin,numeric,resultNum]
  rw [result]
  split
  · rw [if_pos (by omega)]
  split
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega),first (a := (a.val p ρ).num) (by omega) (by omega) (by omega)]

#print axioms readInt
#print axioms wroteHolds
#print axioms equationVal
end Makoto.S1.Raw.Full.Goal.Erased.Little
