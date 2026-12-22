import Std

/-! Scalar and vector conversions. Input lanes are fixed before the loop.
    The element primitive can change the state or fail. Only a normal
    loop exit publishes the entire register. -/
namespace NiuePay.ConcreteVector
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev Reg (w : Nat) := Nat → BitVec w
abbrev Convert (w : Nat) (σ : Type) := BitVec w → σ → σ × Option (BitVec w)

variable {w : Nat} {σ : Type}

structure Result (w : Nat) (σ : Type) where
  state : σ
  output : Option (Reg w)

def start (n : Nat) (merge : Bool) (prior : Reg w) : Reg w :=
  if n = 1 ∧ merge then prior else fun _ => 0

def put (r : Reg w) (i : Nat) (v : BitVec w) : Reg w :=
  fun j => if j = i then v else r j

/-- Sail foreach over the ordered element numbers. -/
def foreachLane (op : Convert w σ) (src : Reg w) :
    List Nat → Reg w → σ → Result w σ
  | [],r,s => ⟨s,some r⟩
  | i::is,r,s =>
    let (s',v) := op (src i) s
    match v with
    | none => ⟨s',none⟩
    | some x => foreachLane op src is (put r i x) s'

/-- C uses an inclusive signed limit and an exception test immediately
    after the element call. The outer option denotes exhausted fuel. -/
def loop (op : Convert w σ) (src : Reg w) (last : Int) :
    Nat → Nat → Reg w → σ → Option (Result w σ)
  | 0,_,_,_ => none
  | fuel+1,i,r,s =>
    if (i : Int) > last then some ⟨s,some r⟩ else
    let (s',v) := op (src i) s
    match v with
    | none => some ⟨s',none⟩
    | some x => loop op src last fuel (i+1) (put r i x) s'

theorem ordered (op : Convert w σ) (src r : Reg w) (s : σ)
    (i count fuel : Nat) (enough : count < fuel) :
    loop op src ((i:Int)+count-1) fuel i r s =
      some (foreachLane op src (List.range' i count) r s) := by
  induction count generalizing i fuel r s with
  | zero =>
    cases fuel
    · omega
    · rw [loop, if_pos (by omega)]
      rfl
  | succ count ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [loop,if_neg (by omega),List.range'_succ,foreachLane]
      cases h : op (src i) s with
      | mk st val =>
        cases val with
        | none => rfl
        | some y =>
          have step := ih (put r i y) st (i+1) fuel (by omega)
          rw [show (i:Int)+(count+1:Nat)-1 = ↑(i+1:Nat)+(count:Int)-1 by omega]
          exact step

theorem agreement (op : Convert w σ) (src prior : Reg w) (s : σ)
    (n : Nat) (merge : Bool) :
    let r := start n merge prior
    loop op src ((n:Int)-1) (n+1) 0 r s =
      some (foreachLane op src (List.range' 0 n) r s) := by
  simpa using ordered op src (start n merge prior) s 0 n (n+1) (by omega)

theorem outside (op : Convert w σ) (src prior : Reg w) (s : σ)
    (i n j : Nat) (a : j < i ∨ i+n ≤ j) (out : Reg w)
    (h : (foreachLane op src (List.range' i n) prior s).output = some out) :
    out j = prior j := by
  induction n generalizing i prior s with
  | zero =>
    simp [foreachLane] at h
    rw [←h]
  | succ n ih =>
    rw [List.range'_succ,foreachLane] at h
    cases hv : op (src i) s with
    | mk st val =>
      rw [hv] at h
      cases val with
      | none => contradiction
      | some y =>
        have z := ih (put prior i y) st (i+1) (by omega) h
        exact z.trans (by simp [put,show j ≠ i by omega])

theorem inactive (op : Convert w σ) (src prior : Reg w) (s : σ)
    (n j : Nat) (merge : Bool) (hj : n ≤ j) (out : Reg w)
    (h : (foreachLane op src (List.range' 0 n) (start n merge prior) s).output = some out) :
    out j = if n = 1 ∧ merge then prior j else 0 := by
  rw [outside op src _ s 0 n j (by omega) out h]
  unfold start
  split <;> rfl

theorem active (op : Convert w σ) (f : BitVec w → BitVec w)
    (returns : ∀ x st, (op x st).2 = some (f x)) (src prior : Reg w) (s : σ)
    (i n j : Nat) (a : i ≤ j ∧ j < i+n) (out : Reg w)
    (h : (foreachLane op src (List.range' i n) prior s).output = some out) :
    out j = f (src j) := by
  induction n generalizing i prior s with
  | zero => omega
  | succ n ih =>
    rw [List.range'_succ,foreachLane] at h
    cases hv : op (src i) s with
    | mk st val =>
      rw [hv] at h
      have v := returns (src i) s
      rw [hv] at v
      change val = some (f (src i)) at v
      subst val
      by_cases eq : j = i
      · subst j
        rw [outside op src (put prior i (f (src i))) st (i+1) n i (by omega) out h]
        simp [put]
      · exact ih (put prior i (f (src i))) st (i+1) (by omega) h

theorem successful (op : Convert w σ) (f : BitVec w → BitVec w)
    (returns : ∀ x st, (op x st).2 = some (f x)) (src prior : Reg w) (s : σ)
    (indices : List Nat) : ∃ out, (foreachLane op src indices prior s).output = some out := by
  induction indices generalizing prior s with
  | nil => exact ⟨prior,rfl⟩
  | cons i rest ih =>
    simp only [foreachLane,returns]
    apply ih

theorem firstFailure (op : Convert w σ) (src prior : Reg w) (i : Nat) (is : List Nat)
    (s failed : σ) (fault : op (src i) s = (failed,none)) :
    foreachLane op src (i::is) prior s = ⟨failed,none⟩ := by
  simp [foreachLane,fault]

theorem widths (size n : Nat) (ok : size = 16 ∨ size = 32 ∨ size = 64)
    (fit : n*size ≤ 128) (i : Nat) (live : i < n) :
    i < 8 ∧ (i+1)*size ≤ 128 ∧ (i:Int) < 2^63-1 ∧ (n:Int)-1 < 2^63 := by
  rcases ok with rfl|rfl|rfl <;> omega

/-- The MOVI clause occurs first in the priority order. -/
def movi (word : Nat) : Prop :=
  word / 2^31 % 2 = 0 ∧ word / 2^19 % 1024 = 480 ∧ word / 2^10 % 4 = 1

theorem alias84 (word : Nat) (top : word / 2^31 % 2 = 0)
    (hi : word / 2^19 % 2048 = 1504) (low : word / 2^10 % 4 = 1) : movi word := by
  unfold movi
  omega

theorem alias85 (word : Nat) (top : word / 2^31 % 2 = 0)
    (hi : word / 2^19 % 2048 = 480) (low : word / 2^10 % 8 = 5) : movi word := by
  unfold movi
  omega

theorem alias406 (word : Nat) (top : word / 2^31 % 2 = 0)
    (hi : word / 2^19 % 1024 = 480) (low : word / 2^10 % 64 = 61) : movi word := by
  unfold movi
  omega

#print axioms ordered
#print axioms agreement
#print axioms outside
#print axioms inactive
#print axioms active
#print axioms successful
#print axioms firstFailure
#print axioms widths
#print axioms alias84
#print axioms alias85
#print axioms alias406
end NiuePay.ConcreteVector
