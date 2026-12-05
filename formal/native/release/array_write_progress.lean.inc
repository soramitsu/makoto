import Lean

namespace Norito.Release.ArrayWriteProgress
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

abbrev Word := BitVec 64
abbrev Byte := BitVec 8
inductive Layout | fixed | compact | dense deriving DecidableEq, Repr

def Layout.stride : Layout → Nat | .fixed => 9 | .compact => 2 | .dense => 1

structure Args where
  layout : Layout
  start : Word
  capacity : Word
  count : Word
  input : Nat → Byte

def cursor (a : Args) (i : Nat) := a.start.toNat + i*a.layout.stride

def fits (a : Args) : Prop := cursor a a.count.toNat ≤ a.capacity.toNat

/-- The two native guards are an unsigned subtraction with borrow followed by
    an unsigned division by the selected stride. -/
def admissible (a : Args) : Bool := a.start.toNat ≤ a.capacity.toNat &&
  a.count.toNat ≤ (a.capacity.toNat-a.start.toNat)/a.layout.stride

theorem guardBounds (a : Args) : admissible a = true ↔ fits a := by
  have nz : 0 < a.layout.stride := by cases a.layout <;> decide
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq,Nat.le_div_iff_mul_le nz,fits,cursor]
  omega

theorem sliceBounds (a : Args) (i : Nat) (ok : fits a) (live : i < a.count.toNat) :
    cursor a i + a.layout.stride ≤ a.capacity.toNat ∧ i < a.count.toNat ∧
    cursor a i + a.layout.stride < 2^64 := by
  have scaled := Nat.mul_le_mul_right a.layout.stride live
  rw [Nat.succ_mul] at scaled
  have top := a.capacity.isLt
  unfold fits cursor at *
  omega

-- These are the unsigned conditions actually tested in each record iteration.
-- In the Compact arm ccmp #2 sets C=1,Z=0, and ccmp #0 sets C=0,Z=0.
-- The Fixed vector threshold tests stride-2 against eight.
def direct (l : Layout) (pos lim : Nat) : Bool :=
  match l with
  | .compact =>
    let hi := if 1 ≤ lim-pos then pos > lim else True
    let lo := if hi then pos < lim else True
    decide lo && pos+1 < lim
  | .dense => pos < lim
  | .fixed => pos ≤ lim && 8 ≤ lim-pos && decide (7 < 8) && pos+8 < lim

theorem guardsTakeDirect (l : Layout) (p n : Nat) (room : p+l.stride ≤ n) : direct l p n = true := by
  cases l <;> simp [Layout.stride] at room <;> simp [direct] <;> omega

inductive Access | load (offset : Nat) (value : Byte) | store (offset : Nat) (value : Byte)
  deriving DecidableEq, Repr

-- The native byte operations in execution order. The Fixed header contains
-- 1 followed by seven zero bytes. Dense has only a data byte.
def record (l : Layout) (p i : Nat) (b : Byte) : List Access :=
  let tail := [Access.load i b,.store (p+l.stride-1) b]
  match l with
  | .compact => .store p 1 :: tail
  | .dense => tail
  | .fixed => .store p 1 :: (List.range 7).map (fun j => .store (p+1+j) 0) ++ tail

def allowed (a : Args) (i : Nat) : Access → Prop
  | .load n b => n = i ∧ n < a.count.toNat ∧ b = a.input i
  | .store n _ => cursor a i ≤ n ∧ n < cursor a i + a.layout.stride ∧ n < a.capacity.toNat

theorem recordLoans (a : Args) (i : Nat) (ok : fits a) (live : i < a.count.toNat) :
    ∀ op ∈ record a.layout (cursor a i) i (a.input i), allowed a i op := by
  have room := (sliceBounds a i ok live).1
  intro op h
  generalize hp : cursor a i = p at *
  cases l : a.layout <;> simp [l,Layout.stride] at room
  all_goals simp [l,record,Layout.stride] at h
  case fixed =>
    rcases h with rfl | ⟨j,hj,rfl⟩ | rfl | rfl <;> simp_all [allowed,Layout.stride] <;> omega
  case compact => rcases h with rfl | rfl | rfl <;> simp_all [allowed,Layout.stride] <;> omega
  case dense => rcases h with rfl | rfl <;> simp_all [allowed,Layout.stride] <;> omega

inductive Branch | direct | self deriving DecidableEq, Repr
inductive State | entry | body (index : Nat) | spinning deriving DecidableEq, Repr
inductive Result | ret (value : Option Nat) | next (s : State) | outside deriving DecidableEq, Repr
inductive Arm | badStart | badCount | empty | begin_ (l : Layout) | item (l : Layout) (last : Bool)
  | enterSpin | spin | outside deriving DecidableEq, Repr

def span (first count : Nat) := (List.range count).map (first+·)

def Arm.trace : Arm → List Nat
  | .badStart => span 0 9 ++ span 13 3
  | .badCount => span 0 16
  | .empty => span 0 13 ++ [16,48,49]
  | .begin_ l => span 0 13 ++ span 16 8 ++ (match l with
      | .dense => [50,51] | .compact => span 24 4 | .fixed => [24,25] ++ span 63 15)
  | .item l last => (match l with
      | .dense => span 57 3 ++ span 52 5
      | .compact => span 34 5 ++ span 41 4 ++ span 28 6
      | .fixed => span 86 9 ++ [138,139] ++ (List.replicate 7 (span 140 4)).flatten ++ span 144 3 ++ span 78 8)
      ++ (if last then [150,151,152] else [])
  | .enterSpin => span 57 3
  | .spin => [59]
  | .outside => []

def Arm.cost (r : Arm) := r.trace.length

def bodyPC : Layout → Nat | .dense => 57 | .compact => 34 | .fixed => 86

def advance (mode : Branch) (a : Args) : State → Arm × Result
  | .entry =>
    if a.capacity.toNat < a.start.toNat then (.badStart,.ret none)
    else if (a.capacity.toNat-a.start.toNat)/a.layout.stride < a.count.toNat then (.badCount,.ret none)
    else if a.count.toNat = 0 then (.empty,.ret (some a.start.toNat))
    else (.begin_ a.layout,.next (.body 0))
  | .body i =>
    if !direct a.layout (cursor a i) a.capacity.toNat then (.outside,.outside)
    else if mode = .self ∧ a.layout = .dense then (.enterSpin,.next .spinning)
    else if i+1 = a.count.toNat then (.item a.layout true,.ret (some (cursor a (i+1))))
    else (.item a.layout false,.next (.body (i+1)))
  | .spinning => if mode = .self then (.spin,.next .spinning) else (.outside,.outside)

inductive Runs (mode : Branch) (a : Args) : State → Nat → Option Nat → Prop where
  | ret {s arm v} (eqn : advance mode a s = (arm,.ret v)) : Runs mode a s arm.cost v
  | more {s arm t n v} (eqn : advance mode a s = (arm,.next t)) (tail : Runs mode a t n v) :
      Runs mode a s (arm.cost+n) v

private theorem costs (l : Layout) : (Arm.item l false).cost ≤ 50 ∧ (Arm.item l true).cost ≤ 53 ∧
    (Arm.begin_ l).cost ≤ 38 := by cases l <;> decide +kernel

private theorem bodyReturns (a : Args) (ok : fits a) (left i : Nat) (sum : i+left+1 = a.count.toNat) :
    ∃ n, Runs .direct a (.body i) n (some (cursor a a.count.toNat)) ∧ n ≤ 50*(left+1)+3 := by
  induction left generalizing i with
  | zero =>
    have end_ : i+1 = a.count.toNat := by omega
    have h := guardsTakeDirect _ _ _ (sliceBounds a i ok (by omega)).1
    exact ⟨_,.ret (by simp [advance,h,end_]), (costs a.layout).2.1⟩
  | succ k ih =>
    have h := guardsTakeDirect _ _ _ (sliceBounds a i ok (by omega)).1
    have cont : i+1 ≠ a.count.toNat := by omega
    obtain ⟨n,run,bound⟩ := ih (i+1) (by omega)
    refine ⟨_,Runs.more (arm := .item a.layout false) (by simp [advance,h,cont]) run,?_⟩
    have m := (costs a.layout).1
    omega

def expected (a : Args) := if admissible a then some (cursor a a.count.toNat) else none

theorem allReturns (a : Args) : ∃ n, Runs .direct a .entry n (expected a) ∧ n ≤ 50*a.count.toNat+41 := by
  by_cases start : a.capacity.toNat < a.start.toNat
  · have bad : ¬a.start.toNat ≤ a.capacity.toNat := by omega
    refine ⟨_,Runs.ret (arm := .badStart) (by simp [advance,start,expected,admissible,bad]),?_⟩
    have c : Arm.badStart.cost = 12 := by decide +kernel
    omega
  by_cases count : (a.capacity.toNat-a.start.toNat)/a.layout.stride < a.count.toNat
  · have bad : ¬a.count.toNat ≤ (a.capacity.toNat-a.start.toNat)/a.layout.stride := by omega
    refine ⟨_,Runs.ret (arm := .badCount) (by simp [advance,start,count,admissible,expected,bad]),?_⟩
    have c : Arm.badCount.cost = 16 := by decide +kernel
    omega
  have yes : admissible a = true := by simp [admissible]; omega
  cases nonempty : a.count.toNat with
  | zero =>
    refine ⟨_,Runs.ret (arm := .empty) (by simp [advance,nonempty,start,expected,yes,cursor]),?_⟩
    decide +kernel
  | succ left =>
    have begin_ : advance .direct a .entry = (.begin_ a.layout,.next (.body 0)) := by
      simp only [advance,if_neg start,if_neg count]; simp [nonempty]
    obtain ⟨n,run,bound⟩ := bodyReturns a ((guardBounds a).mp yes) left 0 (by omega)
    refine ⟨_,.more begin_ (by simpa [expected,yes] using run),?_⟩
    have c := (costs a.layout).2.2
    omega

private def witness : Args := ⟨.dense,0,1,1,fun _ => 37⟩

theorem spinsFromEntry {n v} : ¬Runs .self witness .entry n v := by
  have a : advance .self witness .entry = (.begin_ .dense,.next (.body 0)) := by decide +kernel
  have b : advance .self witness (.body 0) = (.enterSpin,.next .spinning) := by decide +kernel
  have never {t w} (h : Runs .self witness .spinning t w) : False := by
    generalize hs : State.spinning = s at h
    induction h with
    | ret eqn => cases hs; simp [advance] at eqn
    | more eqn _ ih => cases hs; simp [advance] at eqn; exact ih eqn.2
  intro trace
  cases trace with
  | ret h => rw [a] at h; simp at h
  | more h rest =>
    rw [a] at h; cases h
    cases rest with
    | ret h => rw [b] at h; simp at h
    | more h rem => rw [b] at h; cases h; exact never rem

end Norito.Release.ArrayWriteProgress
