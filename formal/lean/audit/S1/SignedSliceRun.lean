import SignedSliceSyntax
import ForestRunRanges

/-! The two signed inputs of the product are copied independently.
The checked casts precede the range check. Only its two destinations
may appear in the mutable loan, including at writeback. -/
namespace Makoto.S1.SignedSlice
open Loans
set_option maxHeartbeats 1600000

def prepare (s : Frame) : Except Fault Frame := do
  let t ← execute ⟨6,0⟩ s (.bind 5 (.binary .mul (.copy 2) (.copy 3)))
  let u ← execute ⟨6,1⟩ t (.bind 6 (.binary .add (.copy 1) (.copy 5)))
  let v ← execute ⟨6,2⟩ u (.bind 7 (.binary .add (.copy 6) (.copy 4)))
  let w ← execute ⟨6,3⟩ v (.bind 8 (.cast (.copy 6) .usize false))
  let z ← execute ⟨6,4⟩ w (.bind 9 (.cast (.copy 7) .usize false))
  execute ⟨6,5⟩ z (.range ⟨0,[]⟩ (.copy 8) (.copy 9) 10 11)

def loan := projected 0 0 [.range 10 11]

def fill (value : Nat) (s : Frame) : Except Fault Frame := do
  runLoan 6 loan (putFirst value) (← prepare s)

def input (s : Frame) (x i j d : Int) :=
  s 1 = some (.num .i64 x) ∧ s 2 = some (.num .i64 i) ∧
  s 3 = some (.num .i64 j) ∧ s 4 = some (.num .i64 d)

def put (s : Frame) (i : Nat) (n : Int) := setSlot s i (some (.num .i64 n))
def atU (s : Frame) (i n : Nat) := setSlot s i (some (.num .usize n))

variable {q : Shape} {s : Frame} {xs : List Value} {x i j d : Int} {k l h n v : Nat}

private theorem copied (src : s k = some (.num .i64 x)) :
    operand s (.copy k) = some (.num .i64 x,s) := by
  simp [operand,readSlot,src,Value.num,Value.allowed,guard]

private theorem multiply (a : s 2 = some (.num .i64 i)) (b : s 3 = some (.num .i64 j))
    (fit : SignedScale.Word (i*j)) :
    execute ⟨6,0⟩ s (.bind 5 (.binary .mul (.copy 2) (.copy 3))) = .ok (put s 5 (i*j)) := by
  simp only [execute,eval,copied a,copied b,need,Bind.bind,Except.bind]
  change (do
    let (x,t) ← (do
      let z ← checked ⟨6,0⟩ .i64 (i*j)
      pure (Value.scalar z,s))
    pure (setSlot t 5 (some x))) = _
  rw [checked,if_pos (show Ty.i64.Fits (i*j) from fit)]
  rfl

private theorem add (site dst : Nat) (a : s l = some (.num .i64 i))
    (b : s h = some (.num .i64 j)) (fit : SignedScale.Word (i+j)) :
    execute ⟨6,site⟩ s (.bind dst (.binary .add (.copy l) (.copy h))) = .ok (put s dst (i+j)) := by
  simp only [execute,eval,copied a,copied b,need,Bind.bind,Except.bind]
  change (do
    let (x,t) ← (do
      let z ← checked ⟨6,site⟩ .i64 (i+j)
      pure (Value.scalar z,s))
    pure (setSlot t dst (some x))) = _
  rw [checked,if_pos (show Ty.i64.Fits (i+j) from fit)]
  rfl

theorem cast_ok (site dst : Nat) (src : s k = some (.num .i64 x))
    (ok : 0 ≤ x) (fit : x.toNat < 2^64) :
    execute ⟨6,site⟩ s (.bind dst (.cast (.copy k) .usize false)) = .ok (atU s dst x.toNat) := by
  have small : Ty.usize.Fits x := by
    simpa only [Int.toNat_of_nonneg ok] using Forest.fits fit
  simp only [execute,eval,copied src,need,Bind.bind,Except.bind,atU,
    Value.num,checked,if_pos small,Int.toNat_of_nonneg ok]
  rfl

def Ready (s t : Frame) (xs : List Value) (l h : Nat) :=
  t 0 = some (.array xs) ∧ index t 10 = some l ∧ index t 11 = some h ∧
  l < h ∧ h ≤ xs.length ∧ ∀ k, (0 < k ∧ k < 5) ∨ 12 ≤ k → t k = s k

theorem prepare_ok (fit : Fits n x i j d) (args : input s x i j d) (small : n ≤ 65535)
    (src : s 0 = some (.array xs)) (size : xs.length = n) (live : Forest.Bytes xs) :
    ∃ t, prepare s = .ok t ∧ Ready s t xs (x+i*j).toNat (x+i*j+d).toNat := by
  obtain ⟨start,a,b,width⟩ := args
  obtain ⟨m,y,z,pos,ord,inside⟩ := fit
  let l := (x+i*j).toNat
  let h := (x+i*j+d).toNat
  have low : l < h := by unfold l h; omega
  have upper : h ≤ xs.length := by unfold h; omega
  have lf : l < 2^64 := by omega
  have hf : h < 2^64 := by omega
  let t := put s 5 (i*j)
  let u := put t 6 (x+i*j)
  let v := put u 7 (x+i*j+d)
  let w := atU v 8 l
  let r := atU w 9 h
  let out := atU (atU r 10 l) 11 h
  have first := add (s := t) (l := 1) (i := x) (j := i*j) (h := 5) 1 6 start rfl y
  have last := add (s := u) (h := 4) (j := d) (i := x+i*j) (l := 6) 2 7 rfl width z
  have cl := cast_ok (s := v) (x := x+i*j) (k := 6) 3 8 rfl pos lf
  have ch := cast_ok (s := w) (k := 7) (x := x+i*j+d) 4 9 rfl (by omega) hf
  have range := Forest.copied_range (s := r) (r := 0) (dst := 8) (l := l) (h := h)
    ⟨6,5⟩ rfl rfl src live low upper
  refine ⟨out,?_,src,?_,?_,low,upper,?_⟩
  · dsimp only [r,w,v,u,t,l,h] at first last cl ch range
    simp only [prepare,multiply a b m,first,last,cl,ch,range,Bind.bind,Except.bind]
    rfl
  · have slot : out 10 = some (.num .usize l) := rfl
    simp [index,slot,Value.num,guard,Forest.fits lf]
    rfl
  · have slot : out 11 = some (.num .usize h) := rfl
    simp [index,slot,Value.num,guard,Forest.fits hf]
    rfl
  intro k off
  simp only [out,r,w,v,u,t,atU,put,setSlot]
  repeat' split
  all_goals first | rfl | omega

theorem call_ok {t : Frame} (ready : Ready s t xs l h) (live : Forest.Bytes xs)
    (small : v < 256) :
    runLoan 6 loan (putFirst v) t = .ok (setSlot t 0 (some (.array (xs.set l (.num .u8 v))))) := by
  obtain ⟨src,left,right,ord,bound,_⟩ := ready
  let a : Range := ⟨10,11,l,h⟩
  have valid : a.Valid t 0 xs.length (a.slice xs) :=
    ⟨by simp [a],by simp [a],left,right,Nat.le_of_lt ord,bound,
      Range.slice_length (a := a) (Nat.le_of_lt ord) bound⟩
  have readable : ∀ y ∈ a.slice xs, y.allowed .read = true :=
    fun y seen => live.live .read y (List.mem_of_mem_drop (List.mem_of_mem_take seen))
  have mem : 0 < (a.slice xs).length := by rw [valid.size]; exact Nat.sub_pos_of_lt ord
  let ins : Frame := setSlot (fun _ => none) 0 (some (.array (a.slice xs)))
  let result := setSlot (setSlot ins 1 (some (.num .usize 0))) 0
    (some (.array ((a.slice xs).set 0 (.num .u8 v))))
  have snap : snapshot t (fun _ => none) [a.loan 0 0] = some ins :=
    snapshot_range src valid (allowed_all_iff.mpr readable)
  have ran : putFirst v ins = .ok result := putFirst_ok (if_pos rfl) readable mem small
  have back := restore_first (out := result) (i := 0) (y := .num .u8 v)
    src valid ord (if_pos rfl)
  exact runLoan_ok (g := a.loan 0 0) (site := 6) snap ran back

def Shape.Correct (q : Shape) :=
  ∀ x i j d, q.Input x i j d → ∀ s xs, input s x i j d → s 0 = some (.array xs) →
    xs.length = q.n → Forest.Bytes xs →
    let k := (x+i*j).toNat
    ∃ t ys, fill q.value s = .ok t ∧ t 0 = some (.array ys) ∧
      ys.length = xs.length ∧ Forest.Bytes ys ∧ ys[k]? = some (.num .u8 q.expect) ∧
      (∀ m, m ≠ k → ys[m]? = xs[m]?) ∧
      ∀ r, (0 < r ∧ r < 5) ∨ 12 ≤ r → t r = s r

theorem Shape.correct (bound : q.Bounded) (ok : q.Safe) : q.Correct := by
  intro x i j d pre s xs args src size live
  obtain ⟨t,done,ready⟩ := prepare_ok (ok.2 _ _ _ _ pre) args bound.1 src size live
  have call := call_ok ready live bound.2.1
  obtain ⟨_,_,_,ord,inside,stable⟩ := ready
  let k := (x+i*j).toNat
  let ys := xs.set k (.num .u8 q.value)
  refine ⟨setSlot t 0 (some (.array ys)),ys,?_,rfl,List.length_set,?_,?_,?_,?_⟩
  · simp only [fill,done,Bind.bind,Except.bind,call]
    rfl
  · refine live.set _ ⟨↑q.value,rfl,?_⟩
    have small := bound.2.1
    change 0 ≤ (q.value : Int) ∧ (q.value : Int) ≤ 255
    omega
  · rw [← ok.1]
    exact List.getElem?_set_self (Nat.lt_of_lt_of_le ord inside)
  · intro m ne
    exact List.getElem?_set_ne (Ne.symm ne)
  intro r off
  exact (slot_frame _ _ (show r ≠ 0 by omega)).trans (stable r off)

end Makoto.S1.SignedSlice
