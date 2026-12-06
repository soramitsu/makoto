import Utf8Pack
set_option linter.unusedSimpArgs false
namespace Norito.Release.PrefixResult
open Norito.Release.Utf8Pack
abbrev Reader := Nat → Nat
abbrev Answer := Option (Nat × Nat)

/-- Each marked byte adds one seven-bit little-endian group. Requiring the
    higher-order tail to be positive excludes every non-minimal representation. -/
inductive Code (rd : Reader) : Nat → Nat → Nat → Prop where
  | last {p} (small : rd p<128) : Code rd p (rd p) 1
  | more {p v n} (marker : 128≤rd p) (positive : 0<v) (tail : Code rd (p+1) v n) :
      Code rd p (rd p%128+128*v) (n+1)

def limit (depth : Nat) := 2^(64-7*depth)-1

theorem budget (d : Nat) (h : d<9) : limit d = 127+128*limit (d+1) ∧ 127≤limit d := by
  have split : 64-7*d = (64-7*(d+1))+7 := by omega
  have pos : 0<(2:Nat)^(64-7*(d+1)) := Nat.two_pow_pos _
  simp only [limit,split,Nat.pow_add]
  omega

theorem budgetLast : limit 9=1 := by decide

/-- This is the actual last-group and continuation classification at the
    compact digit cutpoint, applied before accumulating the returned byte. -/
def action (d b : Nat) :=
  if d=9 then (if b=1 then 1 else 0) else if b≥128 then 2 else if d≠0 ∧ b=0 then 0 else 1

def decode (rd : Reader) (d p : Nat) : Nat → Answer
  | 0 => none
  | n+1 =>
    let b := rd p
    let tag := action d b
    if tag=1 then some (b,1) else if tag=2 then
      (decode rd (d+1) (p+1) n).map fun (v,w) => (b%128+128*v,w+1)
    else none

theorem classes (d b : Nat) (depth : d≤9) :
    (action d b=1 ↔ b<128 ∧ b≤limit d ∧ (d=0 ∨ 0<b)) ∧
    (action d b=2 ↔ 128≤b ∧ d<9) := by
  by_cases last : d=9
  · subst d;by_cases one : b=1 <;> simp [action,budgetLast,one] <;> omega
  · have hi := (budget d (by omega)).2
    unfold action
    simp only [last,if_false]
    by_cases marked : 128≤b <;> by_cases initial : d=0 <;> by_cases z : b=0 <;> simp_all <;> omega

theorem sound (rd : Reader) (d p bytes v w : Nat) (depth : d≤9)
    (ret : decode rd d p bytes=some (v,w)) :
    Code rd p v w ∧ w≤bytes ∧ v≤limit d ∧ (d=0 ∨ 0<v) := by
  induction bytes generalizing d p v w with
  | zero => simp [decode] at ret
  | succ bytes ih =>
    rw [decode] at ret
    dsimp only at ret
    split at ret
    next terminal =>
      cases ret
      have facts := (classes d (rd p) depth).1.mp terminal
      exact ⟨.last facts.1,by omega,facts.2⟩
    next _ =>
      split at ret
      next marker =>
        have m := (classes d (rd p) depth).2.mp marker
        cases eq : decode rd (d+1) (p+1) bytes with
        | none => simp [eq] at ret
        | some pair =>
          obtain ⟨q,n⟩ := pair
          simp [eq] at ret
          obtain ⟨rfl,rfl⟩ := ret
          obtain ⟨tail,nBound,vBound,pos⟩ := ih (d+1) (p+1) q n (by omega) eq
          have budgets := (budget d m.2).1
          have low := Nat.mod_lt (rd p) (by decide : 0<128)
          exact ⟨.more m.1 (by omega) tail,by omega,by omega,by omega⟩
      next _ => simp at ret

theorem complete (rd : Reader) (d p v w : Nat) (encoded : Code rd p v w)
    (bytes : Nat) (fits : w≤bytes) (depth : d≤9) (maxVal : v≤limit d) (pos : d=0 ∨ 0<v) :
    decode rd d p bytes=some (v,w) := by
  induction encoded generalizing d bytes with
  | last small =>
    cases bytes with
    | zero => omega
    | succ bytes =>
      rw [decode]
      simp [(classes _ _ depth).1.mpr ⟨small,maxVal,pos⟩]
  | @more p v w marker nonzero tail ih =>
    have dlt : d<9 := by
      by_cases eq : d=9
      · rw [eq,budgetLast] at maxVal;omega
      · omega
    have bs := (budget d dlt).1
    have actions := classes d (rd p) depth
    cases bytes with
    | zero => omega
    | succ bytes =>
      rw [decode]
      simp [show action d (rd p)≠1 by intro a;have := (actions.1.mp a).1;omega,
        actions.2.mpr ⟨marker,dlt⟩,ih (d+1) bytes (by omega) (by omega) (by omega) (by omega)]

/-- X10 is the low accumulator. Update it on every digit as the decoded
    low-seven-bit group shifted by seven times the current depth. -/
def machine (rd : Reader) (d p acc : Nat) : Nat → Answer
  | 0 => none
  | n+1 =>
    let b := rd p
    let val := acc+(b%128)*128^d
    let tag := action d b
    if tag=1 then some (val,p+1) else if tag=2 then machine rd (d+1) (p+1) val n else none

theorem machineDecode (rd : Reader) (d p acc n : Nat) (depth : d≤9) :
    machine rd d p acc n = (decode rd d p n).map (fun (v,w) => (acc+v*128^d,p+w)) := by
  induction n generalizing d p acc with
  | zero => rfl
  | succ n ih =>
    rw [machine,decode]
    dsimp only
    by_cases end_ : action d (rd p)=1
    · have b := (classes _ _ depth).1.mp end_
      simp [end_,Nat.mod_eq_of_lt b.1]
    by_cases more : action d (rd p)=2
    · have dep := (classes _ _ depth).2.mp more
      simp only [end_,if_false,more,if_true,ih (d+1) (p+1) _ (by omega)]
      cases eq : decode rd (d+1) (p+1) n with
      | none => rfl
      | some pair =>
        obtain ⟨v,w⟩ := pair
        simp [Nat.pow_succ,Nat.add_mul,Nat.add_assoc,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,
          Nat.add_comm 1 w]
    · simp [end_,more]

end Norito.Release.PrefixResult
