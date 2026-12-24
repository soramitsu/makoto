import LoanLengthsClaims

/-! Converting mathematical list facts to the executable S1 guards.
Only length preservation is required for a bound. The list element types
on the two sides need not coincide. -/
namespace Makoto.S1.Loans.Nested.Borrow.Lengths.Transport
set_option autoImplicit false
set_option maxHeartbeats 5000000

structure Checked (ts : Table) (f : Proc) (s : Frame) (p : Place) (op : Op) : Prop where
  tested : advance ts f.slots f.formals s (op.cmd p) = some (op.stage s)
  runs : ∀ site, execute site s (op.cmd p) = .ok (op.stage s)

variable {ts : Table} {f : Proc} {s : Frame} {p : Place} {i j a b k : Nat}
  {α : Type} {xs : List α} {op : Op}

theorem Checked.preserve (ok : Checked ts f s p op) (v : Valid ts f.slots s) :
    Valid ts f.slots (op.stage s) ∧ Keeps f.formals s (op.stage s) :=
  (step v ok.tested ⟨0,0⟩).2

private theorem constant (fit : Ty.usize.Fits k) :
    operand s (numberArg k) = some (.num .usize k,s) := by
  simp [numberArg,natValue,operand,Value.num,Value.literal,fit]

theorem single (same : extent s p = some xs.length)
    (source : (k : Int) < Makoto.Seq.len xs)
    (free : vacant f (occupied s) i = true)
    (fits : Ty.usize.Fits k) : Checked ts f s p (.index i k) := by
  have valid : k < xs.length := Int.ofNat_lt.mp source
  have space : (Op.index i k).space f (occupied s) = true := by simp [Op.space,free,fits]
  refine ⟨advanced same valid space,?_⟩
  intro site
  obtain ⟨_,_,viewed,elems,len⟩ := Borrow.measured same
  rw [len] at valid
  rename_i ys
  have safe : ¬((k : Int) < 0 ∨ (k : Int) ≥ ys.length) := by omega
  simp only [Op.cmd,execute,constant fits,Value.num,need,viewed,elems,
    Bind.bind,Except.bind,if_neg safe]
  rfl

theorem range (same : extent s p = some xs.length)
    (order : (a : Int) ≤ (b : Int)) (high : (b : Int) ≤ Makoto.Seq.len xs)
    (left : vacant f (occupied s) i = true) (right : vacant f (occupied s) j = true)
    (distinct : i ≠ j) (lo : Ty.usize.Fits a) (hi : Ty.usize.Fits b) :
    Checked ts f s p (.window i j a b) := by
  have upper : b ≤ xs.length := Int.ofNat_le.mp high
  have lower := Int.ofNat_le.mp order
  have space : (Op.window i j a b).space f (occupied s) = true := by
    simp [Op.space,left,right,distinct,lower,lo,hi]
  refine ⟨advanced same upper space,?_⟩
  intro site
  obtain ⟨_,ys,viewed,elems,len⟩ := Borrow.measured same
  rw [len] at upper
  have safe : ¬((a : Int) < 0 ∨ (b : Int) < a ∨ (b : Int) > ys.length) := by omega
  simp only [Op.cmd,execute,constant lo,constant hi,Value.num,need,viewed,elems,Bind.bind,
    Except.bind,beq_iff_eq,if_neg distinct,if_neg safe]
  rfl

theorem distinct (first : S1.index s i = some a) (other : S1.index s j = some b)
    (source : (a : Int) ≠ (b : Int)) : separate s [.index i] [.index j] = true := by
  have diff : a ≠ b := fun same => source (by rw [same])
  have ne : i ≠ j := by
    rintro rfl
    exact diff (Option.some.inj (first.symm.trans other))
  simp [separate,first,other,diff,ne]

theorem outside (left : S1.index s i = some a) (right : S1.index s j = some b)
    {z : Nat} (atIndex : S1.index s z = some k)
    (source : (k : Int) < (a : Int) ∨ (b : Int) ≤ (k : Int)) :
    separate s [.range i j] [.index z] = true := by
  let apart (x lo hi : Option Nat) := match x,lo,hi with
    | some n,some l,some h => n < l || h ≤ n
    | _,_,_ => false
  change apart (S1.index s z) (S1.index s i) (S1.index s j) = true
  rw [atIndex,left,right]
  simpa [apart] using source

theorem positive {ys : List Value}
    (seen : s i = some (.array ys)) (same : ys.length = xs.length)
    (source : Makoto.Seq.len xs > 0) : ∃ x tail, s i = some (.array (x::tail)) := by
  unfold Makoto.Seq.len at source
  cases ys with
  | nil => simp at same; omega
  | cons => exact ⟨_,_,seen⟩

end Makoto.S1.Loans.Nested.Borrow.Lengths.Transport
