import DualSliceSyntax
import BlendRunIndex

/-! Execute the shared arithmetic prefix for the one-root and mixed
callers. The data dependencies of the upper multiply and add are
independent of the computed lower bound. -/
namespace Makoto.S1.DualSlice
open Loans
open Forest (Delta)
open SignedSlice (put atU cast_ok)
set_option maxHeartbeats 1800000

def input (a d : Nat) (s : Frame) (x i j y k l : Int) :=
  s a = some (.num .i64 x) ∧ s d = some (.num .i64 i) ∧
  s (d+1) = some (.num .i64 j) ∧ s (d+2) = some (.num .i64 y) ∧
  s (d+3) = some (.num .i64 k) ∧ s (d+4) = some (.num .i64 l)

def calculate (a d : Nat) (s : Frame) : Except Fault Frame := do
  let t ← execute ⟨6,0⟩ s (.bind (d+5) (.binary .mul (.copy d) (.copy (d+1))))
  let u ← execute ⟨6,1⟩ t (.bind (d+6) (.binary .add (.copy a) (.copy (d+5))))
  let v ← execute ⟨6,2⟩ u (.bind (d+7) (.binary .mul (.copy (d+3)) (.copy (d+4))))
  let w ← execute ⟨6,3⟩ v (.bind (d+8) (.binary .add (.copy (d+2)) (.copy (d+7))))
  let r ← execute ⟨6,4⟩ w (.bind (d+9) (.cast (.copy (d+6)) .usize false))
  execute ⟨6,5⟩ r (.bind (d+10) (.cast (.copy (d+8)) .usize false))

structure Endpoints (d : Nat) (s t : Frame) (lo hi : Nat) : Prop where
  first : t (d+9) = some (.num .usize lo)
  last : t (d+10) = some (.num .usize hi)
  stores : Delta 0 (d+5) (d+11) s t

variable {q : Shape} {s : Frame} {xs : List Value} {x i j y k l : Int} {a d n : Nat}

theorem calculate_ok (fit : Fits n x i j y k l) (args : input a d s x i j y k l)
    (early : a < d) (small : n ≤ 65535) :
    ∃ t, calculate a d s = .ok t ∧ Endpoints d s t (x+i*j).toNat (y+k*l).toNat := by
  obtain ⟨start,step,delta,finish,stride,shift⟩ := args
  obtain ⟨p,lo,r,hi,pos,ord,last⟩ := fit
  let t := put s (d+5) (i*j)
  let u := put t (d+6) (x+i*j)
  let v := put u (d+7) (k*l)
  let w := put v (d+8) (y+k*l)
  let z := atU w (d+9) (x+i*j).toNat
  let out := atU z (d+10) (y+k*l).toNat
  have fixed (m : Nat) (h : m ≤ d+4) : u m = s m :=
    (slot_frame _ _ (by omega)).trans (slot_frame _ _ (by omega))
  have low := Blend.add (s := t) (l := a) (h := d+5) 1 (d+6)
    ((slot_frame _ _ (by omega)).trans start) (if_pos rfl) lo
  have ext := Blend.multiply 2 (d+7) ((fixed _ (by omega)).trans stride)
    ((fixed _ (by omega)).trans shift) r
  have high := Blend.add (s := v) (l := d+2) (h := d+7) 3 (d+8)
    ((slot_frame _ _ (by omega)).trans ((fixed _ (by omega)).trans finish)) (if_pos rfl) hi
  have left := cast_ok (s := w) (x := x+i*j) (k := d+6) 4 (d+9)
    ((slot_frame _ _ (by omega)).trans ((slot_frame _ _ (by omega)).trans (if_pos rfl)))
    pos (by omega)
  have right := cast_ok (s := z) (x := y+k*l) (k := d+8) 5 (d+10)
    ((slot_frame _ _ (by omega)).trans (if_pos rfl)) (by omega) (by omega)
  refine ⟨out,?_,(slot_frame _ _ (by omega)).trans (if_pos rfl),if_pos rfl,?_⟩
  · dsimp only [z,w,v,u,t] at low ext high left right
    simp only [calculate,Blend.multiply 0 (d+5) step delta p,low,ext,high,left,right,
      Bind.bind,Except.bind]
    rfl
  exact (Delta.slot s _ (by omega) (by omega)).trans ((Delta.slot t _ (by omega) (by omega)).trans
    ((Delta.slot u _ (by omega) (by omega)).trans ((Delta.slot v _ (by omega) (by omega)).trans
      ((Delta.slot w _ (by omega) (by omega)).trans (Delta.slot z _ (by omega) (by omega))))))

def loan := projected 0 0 [.range 13 14]

def fill (value : Nat) (s : Frame) : Except Fault Frame := do
  let t ← calculate 1 2 s
  let u ← execute ⟨6,6⟩ t (.range ⟨0,[]⟩ (.copy 11) (.copy 12) 13 14)
  runLoan 7 loan (putFirst value) u

private theorem call_ok {t : Frame} {lo hi v : Nat} (src : t 0 = some (.array xs))
    (left : index t 13 = some lo) (right : index t 14 = some hi)
    (ord : lo < hi) (bound : hi ≤ xs.length) (live : Forest.Bytes xs) (small : v < 256) :
    runLoan 7 loan (putFirst v) t = .ok (setSlot t 0 (some (.array (xs.set lo (.num .u8 v))))) := by
  let a : Range := ⟨13,14,lo,hi⟩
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
  exact runLoan_ok (g := a.loan 0 0) (site := 7) snap ran back

def Shape.Correct (q : Shape) :=
  ∀ x i j y k l, q.Input x i j y k l → ∀ s xs, input 1 2 s x i j y k l →
    s 0 = some (.array xs) → xs.length = q.n → Forest.Bytes xs →
    let a := (x+i*j).toNat
    ∃ t ys, fill q.value s = .ok t ∧ t 0 = some (.array ys) ∧
      ys.length = xs.length ∧ Forest.Bytes ys ∧ ys[a]? = some (.num .u8 q.expect) ∧
      (∀ m, m ≠ a → ys[m]? = xs[m]?) ∧
      Delta 1 7 15 s t

theorem Shape.correct (bound : q.Bounded) (ok : q.Safe) : q.Correct := by
  intro x i j y k l pre s xs args src size live
  have fits := ok.2 _ _ _ _ _ _ pre
  obtain ⟨t,done,ends⟩ := calculate_ok fits args (by decide) bound.1
  obtain ⟨_,_,_,_,pos,ord,last⟩ := fits
  have small := bound.1
  let lo := (x+i*j).toNat
  let hi := (y+k*l).toNat
  have lh : lo < hi := by unfold lo hi; omega
  have ub : hi ≤ xs.length := by unfold hi; omega
  let u := atU (atU t 13 lo) 14 hi
  have root := (ends.stores.off 0 (Nat.zero_le _) (by decide)).trans src
  have range := Forest.copied_range (dst := 11) (r := 0) ⟨6,6⟩ ends.first ends.last root live lh ub
  have first : index u 13 = some lo := by
    have slot : u 13 = some (.num .usize lo) := rfl
    simp [index,slot,Value.num,guard,Forest.fits (show lo < 2^64 by omega)]
  have second : index u 14 = some hi := by
    have slot : u 14 = some (.num .usize hi) := rfl
    simp [index,slot,Value.num,guard,Forest.fits (show hi < 2^64 by omega)]
  have call := call_ok (t := u) root first second lh ub live bound.2.1
  let ys := xs.set lo (.num .u8 q.value)
  refine ⟨setSlot u 0 (some (.array ys)),ys,?_,rfl,List.length_set,?_,?_,?_,?_⟩
  · simp only [fill,done,range,Bind.bind,Except.bind]
    exact call
  · refine live.set _ ⟨↑q.value,rfl,?_⟩
    have tiny := bound.2.1
    change 0 ≤ (q.value : Int) ∧ (q.value : Int) ≤ 255
    omega
  · rw [← ok.1]
    exact List.getElem?_set_self (Nat.lt_of_lt_of_le lh ub)
  · intro m ne
    exact List.getElem?_set_ne (Ne.symm ne)
  have frame : Delta 1 7 15 s t :=
    ⟨fun j _ off => ends.stores.off j (Nat.zero_le _) (by omega),
      fun j _ => ends.stores.scalar j (Nat.zero_le _)⟩
  have store : Delta 1 7 15 t u := (Delta.slot t _ (by decide) (by decide)).trans
    (Delta.slot (atU t 13 lo) _ (by decide) (by decide))
  exact (frame.trans store).trans ⟨fun _ _ _ => slot_frame _ _ (by omega),
    fun _ _ => .inl (slot_frame _ _ (by omega))⟩

end Makoto.S1.DualSlice
