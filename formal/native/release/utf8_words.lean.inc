import Utf8Progress
import Utf8ScalarModel

namespace Norito.Release.WordScan
open Norito.Release.Utf8Progress
open Norito.Release.Utf8Scalar (Route End pack height)

-- These callee-save reloads and the stack adjustment have no write to X2, X9, X12 or PC.
def epilogueStep (w : Nat) :=
  [0xa9497bfd,0xa9484ff4,0xa94757f6,0xa9465ff8,0x910283ff].contains w

-- The private scanner saves different vectors around its Darwin memcpy. None of
-- these additional instructions changes the remaining-byte register X2.
def wordDecode (raw : Array Nat) (base memcpy scalar pc : Nat) : Option Op := do
  let w ← raw[(pc-base)/4]?
  if epilogueStep w || [0x8b1302a1,0x3c9c03a0,0xd10103a0,0xad01c3f1,0xad00cbf3,0x3d8003f4,
      0x3dc013f0,0x3cdc03a0].contains w then return .next (pc+4)
  decode raw base memcpy scalar pc

-- Execute the same scalar counter operations against this function's actual words.
-- Its two reachable scalar exits restore four callee-save pairs before RET.
def tailOp (raw : Array Nat) (ok bad s : Nat) : Route := Id.run do
  let pc := s / 256
  let w := raw[pc]?.getD 0
  if w == 0xd65f03c0 then
    if pc == ok then return .ret .success
    if pc == bad then return .ret .reject
    return .fault
  if epilogueStep w then return .go 1 (s+256) (s+256)
  return Utf8Scalar.project raw s

def validAt (op : Nat → Route) (table : Array Nat) (s : Nat) : Bool :=
  let h := height table s
  if h == 0 then true else match op s with
  | .fault => false
  | .ret _ => true
  | .go c a b => 0 < c && 0 < height table a && c+height table a ≤ h &&
                           0 < height table b && c+height table b ≤ h

def validRow (op : Nat → Route) (table : Array Nat) (row : Nat) :=
  if table[row]?.getD 0 == 0 then true else
    (List.range 256).all fun low => validAt op table (row*256+low)

inductive TailRun (op : Nat → Route) (pick : Nat → Bool) : Nat → Nat → End → Prop where
  | stop {s r} : op s = .ret r → TailRun op pick s 1 r
  | move {s c a b dt r} : op s = .go c a b →
      TailRun op pick (if pick s then a else b) dt r → TailRun op pick s (c+dt) r

theorem tailSound {op tab s} (all : (List.range tab.size).all (validRow op tab) = true)
    (positive : 0 < height tab s) (pick : Nat → Bool) :
    ∃ dt r, TailRun op pick s dt r ∧ dt ≤ height tab s := by
  generalize eq : height tab s = h
  induction h using Nat.strongRecOn generalizing s with
  | ind h ih =>
    have inside : s/256 < tab.size := by
      by_cases hs : s/256 < tab.size
      · exact hs
      · simp [height,Array.getElem?_eq_none (Nat.le_of_not_gt hs)] at positive
    have row := List.all_eq_true.mp all (s/256) (List.mem_range.mpr inside)
    have nz : tab[s/256]?.getD 0 ≠ 0 := by intro hz; simp [height,hz] at positive
    simp only [validRow,beq_iff_eq,nz,↓reduceIte] at row
    have one := List.all_eq_true.mp row (s%256) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have back : s/256*256+s%256 = s := by omega
    rw [back] at one
    simp only [validAt,beq_iff_eq,Nat.ne_of_gt positive,↓reduceIte] at one
    cases step : op s with
    | fault => simp [step] at one
    | ret r => exact ⟨1,r,.stop step,by omega⟩
    | go c a b =>
      simp only [step,Bool.and_eq_true,decide_eq_true_eq] at one
      let q := if pick s then a else b
      have budget : 0 < height tab q ∧ c + height tab q ≤ h := by
        dsimp [q]; split <;> omega
      obtain ⟨dt,r,done,limit⟩ := ih (height tab q) (by omega) budget.1 rfl
      exact ⟨c+dt,r,.move step done,by omega⟩

inductive WholeRun (tab : Nat → Option Row) (cost : Nat → Nat)
    (tail : Nat → Route) (head : Nat) (pick : Nat → Nat → Bool) (clobber : Nat → BitVec 64)
    (byte : Nat → Bool) : Nat → Nat → Nat → Prop where
  | ret {pc n r} : tab pc = some r → eval r.op n (pick pc n) (clobber pc) = .returned →
      WholeRun tab cost tail head pick clobber byte pc n 1
  | short {pc n r dt last} : tab pc = some r → eval r.op n (pick pc n) (clobber pc) = .short →
      TailRun tail byte (pack head n 0 0) dt last → WholeRun tab cost tail head pick clobber byte pc n dt
  | step {pc n r q m dt} : tab pc = some r → eval r.op n (pick pc n) (clobber pc) = .next q m →
      WholeRun tab cost tail head pick clobber byte q m dt → WholeRun tab cost tail head pick clobber byte pc n (cost pc+dt)

theorem complete {tab cost tail head limit} (small : ∀ pc, cost pc ≤ 2)
    (short : ∀ n, 0 < n → n < 16 → ∀ byte, ∃ dt r, TailRun tail byte (pack head n 0 0) dt r ∧ dt ≤ limit)
    (pick clobber byte) {fuel pc n} (run : Reaches tab fuel pc n) :
    ∃ dt, WholeRun tab cost tail head pick clobber byte pc n dt ∧ dt ≤ 2*fuel+limit := by
  induction fuel generalizing pc n with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨r,atPC,next⟩ := run
    have info := next (pick pc n) (clobber pc)
    cases e : eval r.op n (pick pc n) (clobber pc) with
    | returned => exact ⟨1,.ret atPC e,by omega⟩
    | short =>
      rw [e] at info
      obtain ⟨dt,r,done,cap⟩ := short n info.1 info.2 byte
      exact ⟨dt,.short atPC e done,by omega⟩
    | next q m =>
      rw [e] at info
      obtain ⟨dt,done,cap⟩ := ih info
      have bound := small pc
      exact ⟨_,.step atPC e done,by omega⟩
end Norito.Release.WordScan
