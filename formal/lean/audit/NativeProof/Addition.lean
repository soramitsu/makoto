import audit.NativeProof.Comparison
import audit.NativeProof.Kernel

namespace NativeProof.Addition
open CoreExec
open Comparison (Digits Scratch)
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
def head : List Stmt :=
  [(.letv 5 (.binary .ne (.copy 4) (.const (.word 0)))),
   (.branch (.copy 5) [(.letv 7 (.binary .lt (.copy 3) (.const (.word 7)))),
   (.letv 6 (.use (.copy 7)))] [(.letv 6 (.use (.const (.flag false))))])]
def body : List Stmt :=
  [(.bounds 8 (.copy 3) ⟨0, none⟩),
   (.letv 9 (.load ⟨0, some 8⟩)),
   (.letv 10 (.binary .gt (.copy 9) (.const (.word 4294967295)))),
   (.branch (.copy 10) [(.ret (.const (.flag false)))] []),
   (.bounds 11 (.copy 3) ⟨0, none⟩),
   (.letv 12 (.load ⟨0, some 11⟩)),
   (.letv 13 (.binary .mask (.copy 4) (.const (.word 4294967295)))),
   (.letv 14 (.binary .add (.copy 12) (.copy 13))),
   (.bounds 15 (.copy 3) ⟨0, none⟩),
   (.letv 16 (.binary .mask (.copy 14) (.const (.word 4294967295)))),
   (.assign ⟨0, some 15⟩ (.copy 16)),
   (.letv 17 (.binary .shr (.copy 4) (.const (.word 32)))),
   (.letv 18 (.binary .shr (.copy 14) (.const (.word 32)))),
   (.letv 19 (.binary .add (.copy 17) (.copy 18))),
   (.assign ⟨4, none⟩ (.copy 19)),
   (.letv 20 (.load ⟨3, none⟩)),
   (.letv 21 (.binary .add (.copy 20) (.const (.word 1)))),
   (.assign ⟨3, none⟩ (.copy 21))]
def exitBlock : List Stmt :=
  [(.letv 22 (.binary .eq (.copy 4) (.const (.word 0)))),
   (.ret (.copy 22))]
def cycle : Stmt := .loop head (.copy 6) body
def tailCode := cycle :: exitBlock
def compiled : Fn := ⟨23, .letv 3 (.use (.copy 1)) :: .letv 4 (.use (.copy 2)) :: tailCode⟩

private def digit (d : Nat) := d % Limbs.base
private def positive (v : Nat) := Nat.succ (v % (2^64-1))
private theorem positive_fit (v : Nat) : positive v < 2^64 := by
  have := Nat.mod_lt v (by decide : 0 < 2^64-1)
  unfold positive
  omega
private theorem as_positive (v : Nat) (pos : v ≠ 0) (fit : v < 2^64) :
    positive (v-1) = v := by
  unfold positive
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private def low (v : Nat) := positive v % Limbs.base
private def high (v : Nat) := positive v / Limbs.base
private def total (d v : Nat) := digit d + low v
private def extra (d v : Nat) := total d v / Limbs.base
private def carryOut (d v : Nat) := high v + extra d v
private theorem fits (d v : Nat) :
    total d v < 2^64 ∧ carryOut d v < 2^64 := by
  have ⟨a,b,_⟩ := Limbs.carry_limits (digit d) (positive v)
    (Nat.mod_lt _ (by decide : 0 < Limbs.base)) (positive_fit _)
  exact ⟨a,b⟩

def normalized (x : Digits) := x.words.map digit

def put (x : Digits) : Nat → Nat → Digits
  | 0, d => {x with a := d}
  | 1, d => {x with b := d}
  | 2, d => {x with c := d}
  | 3, d => {x with d := d}
  | 4, d => {x with e := d}
  | 5, d => {x with f := d}
  | 6, d => {x with g := d}
  | _, _ => x

def frame (x : Digits) (i v : Nat) (s : Scratch) : Frame :=
  #[.words (normalized x), s 1, s 2, .word i, .word v, s 5, s 6, s 7, s 8, s 9,
    s 10, s 11, s 12, s 13, s 14, s 15, s 16, s 17, s 18, s 19, s 20, s 21, s 22]

private def after (s : Scratch) (k d v : Nat) : Scratch
  | 5 | 6 | 7 => .flag true
  | 10 => .flag false
  | 8 | 11 | 15 | 20 => .word k
  | 9 | 12 => .word (digit d)
  | 13 => .word (low v)
  | 14 => .word (total d v)
  | 16 => .word (digit (total d v))
  | 17 => .word (high v)
  | 18 => .word (extra d v)
  | 19 => .word (carryOut d v)
  | 21 => .word (k+1)
  | j => s j

def result (p : Nat → Option Fn) (fuel : Nat) (f : Frame) (b : List Stmt) :
    Option (Val × Option Val) := do
  let (v, output) ← run p fuel f b
  return (v, ← (some 0 : Option Nat).mapM (fun i => output[i]?))

section
attribute [local cbv_opaque] positive digit high low total extra carryOut
@[local cbv_eval] private theorem neqPositive (v : Nat) :
    binary .ne (.word (positive v)) (.word 0) = some (.flag true) := by rfl
@[local cbv_eval] private theorem eqPositive (v : Nat) :
    binary .eq (.word (positive v)) (.word 0) = some (.flag false) := by rfl
@[local cbv_eval] private theorem digitGuard (d : Nat) :
    binary .gt (.word (digit d)) (.word 0xffffffff) = some (.flag false) := by
  have fit : digit d < 4294967296 := Nat.mod_lt d (by decide : 0 < Limbs.base)
  change some (Val.flag (decide (digit d > 4294967295))) = some (Val.flag false)
  rw [decide_eq_false (by omega : ¬digit d > 4294967295)]
@[local cbv_eval] private theorem maskPositive (v : Nat) :
    binary .mask (.word (positive v)) (.word 0xffffffff) = some (.word (low v)) := low_word _
@[local cbv_eval] private theorem addDigit (d v : Nat) :
    binary .add (.word (digit d)) (.word (low v)) = some (.word (total d v)) :=
  checked_add _ _ (fits d v).1
@[local cbv_eval] private theorem maskTotal (d v : Nat) :
    binary .mask (.word (total d v)) (.word 0xffffffff) = some (.word (digit (total d v))) := low_word _
@[local cbv_eval] private theorem shiftPositive (v : Nat) :
    binary .shr (.word (positive v)) (.word 32) = some (.word (high v)) := high_word _ (positive_fit _)
@[local cbv_eval] private theorem shiftTotal (d v : Nat) :
    binary .shr (.word (total d v)) (.word 32) = some (.word (extra d v)) := high_word _ (fits d v).1
@[local cbv_eval] private theorem addHigh (d v : Nat) :
    binary .add (.word (high v)) (.word (extra d v)) = some (.word (carryOut d v)) :=
  checked_add _ _ (fits d v).2

private theorem active (p : Nat → Option Fn) (fuel k v : Nat) (small : k < 7)
    (x : Digits) (s : Scratch) :
    result p (fuel+24) (frame x k (positive v) s) tailCode =
    result p fuel (frame (put x k (total (x.atD k) v)) (k+1) (carryOut (x.atD k) v)
      (after s k (x.atD k) v)) tailCode := by
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases cases with h | h | h | h | h | h | h <;> subst k <;> cbv

private theorem noCarry (p : Nat → Option Fn) (fuel k : Nat) (x : Digits) (s : Scratch) :
    result p (fuel+7) (frame x k 0 s) tailCode =
    some (.flag true, some (.words (normalized x))) := by cbv

private theorem exhausted (p : Nat → Option Fn) (fuel k v : Nat) (x : Digits) (s : Scratch) :
    result p (fuel+8) (frame x (k+7) (positive v) s) tailCode =
    some (.flag false, some (.words (normalized x))) := by cbv
end

/-- The first component is the unconsumed carry, including on overflow. -/
def model : Nat → Digits → Nat → Nat → Nat × Digits
  | 0, x, _, v => (v,x)
  | n+1, x, k, v =>
    if v = 0 then (0,x) else
    let t := digit (x.atD k) + v % Limbs.base
    model n (put x k t) (k+1) (v/Limbs.base + t/Limbs.base)

private theorem loop_result (p : Nat → Option Fn) (n : Nat) (x : Digits) (k v extra : Nat)
    (len : n = 7-k) (fit : v < 2^64) (s : Scratch) :
    result p (extra+24*n+8) (frame x k v s) tailCode =
      some (.flag ((model n x k v).1 = 0), some (.words (normalized (model n x k v).2))) := by
  induction n generalizing x k v s with
  | zero =>
    by_cases z : v = 0
    · subst v
      exact noCarry p (extra+1) k x s
    · obtain ⟨seed, hv⟩ : ∃ seed, v = positive seed := ⟨v-1, (as_positive v z fit).symm⟩
      subst v
      have done := exhausted p extra (k-7) seed x s
      rw [show k-7+7=k by omega] at done
      simpa [model, z] using done
  | succ n ih =>
    by_cases z : v = 0
    · subst v
      exact noCarry p (extra+24*(n+1)+1) k x s
    · obtain ⟨seed, hv⟩ : ∃ seed, v = positive seed := ⟨v-1, (as_positive v z fit).symm⟩
      subst v
      rw [show extra+24*(n+1)+8 = (extra+24*n+8)+24 by omega,
        active p _ k seed (by omega)]
      simpa only [model, if_neg z, total, low, carryOut, high, Addition.extra] using
        ih (put x k (total (x.atD k) seed)) (k+1) (carryOut (x.atD k) seed)
          (by omega) (fits _ _).2 (after s k (x.atD k) seed)

private def initial (k v : Nat) : Scratch
  | 1 => .word k
  | 2 => .word v
  | _ => .unset

private theorem start (p : Nat → Option Fn) (id fuel : Nat) (hfn : p id = some compiled)
    (x : Digits) (k v : Nat) :
    observe p (fuel+2) id [.words (normalized x), .word k, .word v] (some 0) =
      result p fuel (frame x k v (initial k v)) tailCode := by
  simp only [observe, hfn]
  cbv

theorem all_digits (p : Nat → Option Fn) (id : Nat) (hfn : p id = some compiled)
    (x : Digits) (k v extra : Nat) (fit : v < 2^64) :
    observe p (extra+24*(7-k)+10) id [.words (normalized x), .word k, .word v] (some 0) =
      some (.flag ((model (7-k) x k v).1 = 0), some (.words (normalized (model (7-k) x k v).2))) := by
  rw [start p id (extra+24*(7-k)+8) hfn]
  exact loop_result p _ x k v extra rfl fit _

private theorem update_value (x : Digits) (k t : Nat) (small : k < 7) :
    Limbs.eval (normalized (put x k t)) + Limbs.base^k * digit (x.atD k) =
      Limbs.eval (normalized x) + Limbs.base^k * digit t := by
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases cases with h | h | h | h | h | h | h <;> subst k <;>
    simp [put, normalized, Digits.words, Digits.atD, Limbs.eval, Limbs.base, Nat.mul_add] <;> omega

private theorem iteration_value (x : Digits) (k v : Nat) (small : k < 7) :
    let t := digit (x.atD k) + v % Limbs.base
    Limbs.eval (normalized (put x k t)) + Limbs.base^(k+1) * (v / Limbs.base + t / Limbs.base) =
      Limbs.eval (normalized x) + Limbs.base^k * v := by
  let d := digit (x.atD k)
  let t := d + v % Limbs.base
  change Limbs.eval (normalized (put x k t)) + Limbs.base^(k+1) * _ = _
  have h := update_value x k t small
  have split : digit t + Limbs.base * (v / Limbs.base + t / Limbs.base) = d + v := by
    have a := Nat.mod_add_div v Limbs.base
    have b := Nat.mod_add_div t Limbs.base
    simp only [digit, Nat.mul_add]
    simp only [t] at *; omega
  let c := v / Limbs.base + t / Limbs.base
  have scaled : Limbs.base^k * digit t + Limbs.base^k * (Limbs.base*c) =
      Limbs.base^k*d + Limbs.base^k*v := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    exact congrArg (Limbs.base^k * ·) split
  change Limbs.eval (normalized (put x k t)) + Limbs.base^k * d = _ at h
  change Limbs.eval (normalized (put x k t)) + Limbs.base^(k+1)*c = _
  rw [Nat.pow_succ, Nat.mul_assoc]
  omega

/-- The actual output digit register plus the outgoing carry has exactly
the value of the input register with the shifted word added. -/
theorem conservation (n : Nat) (x : Digits) (k v : Nat) (left : n ≤ 7-k) :
    Limbs.eval (normalized (model n x k v).2) + Limbs.base^(k+n) * (model n x k v).1 =
      Limbs.eval (normalized x) + Limbs.base^k * v := by
  induction n generalizing x k v with
  | zero => simp [model]
  | succ n ih =>
    by_cases z : v = 0
    · simp [model, z]
    · simp only [model, if_neg z]
      rw [show k+(n+1) = k+1+n by omega, ih _ (k+1) _ (by omega)]
      exact iteration_value _ _ _ (by omega)

theorem normal (x : Digits) : Limbs.Normal (normalized x) := by
  intro d hd
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hd
  exact Nat.mod_lt _ (by decide)

theorem normalized_id (x : Digits) (h : Limbs.Normal x.words) : normalized x = x.words := by
  change x.words.map (fun d => d % Limbs.base) = x.words
  calc _ = x.words.map id := List.map_congr_left (fun d hd => Nat.mod_eq_of_lt (h d hd))
       _ = _ := by simp

theorem residue (x : Digits) (k v : Nat) (within : k ≤ 7) :
    let m := model (7-k) x k v
    let value := Limbs.eval (normalized x) + Limbs.base^k*v
    m.1 = value / Limbs.base^7 ∧ Limbs.eval (normalized m.2) = value % Limbs.base^7 := by
  let m := model (7-k) x k v
  have total := conservation (7-k) x k v (Nat.le_refl _)
  rw [show k+(7-k)=7 by omega] at total
  change Limbs.eval (normalized m.2) + Limbs.base^7*m.1 = _ at total
  have bound : Limbs.eval (normalized m.2) < Limbs.base^7 := by
    simpa [normalized, Digits.words] using Limbs.eval_bound _ (normal m.2)
  dsimp only
  rw [← total, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt bound,
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound]
  exact ⟨rfl,rfl⟩

/-- For all legal registers and incoming machine words, the returned flag
reports whether the exact addition fits and the returned register contains
the residue including when the outgoing carry rejects the operation. -/
theorem observed_value (p : Nat → Option Fn) (id : Nat) (hfn : p id = some compiled)
    (x : Digits) (k v extra : Nat) (nx : Limbs.Normal x.words) (fit : v < 2^64) (within : k ≤ 7) :
    let value := Limbs.eval x.words + Limbs.base^k*v
    ∃ out, observe p (extra+24*(7-k)+10) id [.words x.words, .word k, .word v] (some 0) =
      some (.flag (value < Limbs.base^7), some (.words out)) ∧
      Limbs.Normal out ∧ Limbs.eval out = value % Limbs.base^7 := by
  have observed := all_digits p id hfn x k v extra fit
  have ⟨overflow, digits⟩ := residue x k v within
  rw [normalized_id x nx] at observed overflow digits
  refine ⟨_, ?_, normal _, digits⟩
  rw [observed, overflow]
  simp [Nat.div_eq_zero_iff, Limbs.base]

end NativeProof.Addition
