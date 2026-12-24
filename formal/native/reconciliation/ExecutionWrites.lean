import ExecutionOperands

/-! Conditional local writes in Arm decoders. The integer model uses normalized
enum ordinals and Boolean 0/1. State reads and external primitives have a
common reply for the same arguments. The arithmetic projection uses exact
integer conversions along normally returning, representable paths. -/
namespace NiuePay.ExecutionWrites
open ExecutionOperands
set_option autoImplicit false

structure Frame where
  word : Nat
  passed : Bool
  reply : String → List Int → Int

def bit (x : Bool) : Int := if x then 1 else 0
def test (i : Int) : Bool := decide (i ≠ 0)
@[simp] theorem bit_test (x : Bool) : test (bit x) = x := by cases x <;> decide

inductive Binary where
  | eq | ne | lt | conj | disj | mul | shl | sub | add | div | zero

def binary (c : Bool) (x y : Int) : Binary → Int
  | .eq => bit (x == y)
  | .ne => bit (x != y)
  | .lt => bit (decide (x < y))
  | .conj => if c then (if test x then bit (test y) else 0) else bit (test x && test y)
  | .disj => if c then (if test x then 1 else bit (test y)) else bit (test x || test y)
  | .mul => x*y
  | .shl => x*2^y.toNat
  | .sub => x-y
  | .add => x+y
  | .div => x/y
  | .zero => ((BitVec.ofNat y.toNat x.toNat).toNat : Int)

theorem short_circuit (x y : Int) (op : Binary) :
    binary true x y op = binary false x y op := by
  cases op <;> first | rfl | cases h : test x <;> simp [binary,h,bit]

inductive Expr where
  | num (n : Int)
  | field (f : Field)
  | slice (lo w : Nat) (bound : w ≤ 64) (x : Expr)
  | join (w : Nat) (a b : Expr)
  | signed (w : Nat) (x : Expr)
  | extend (w : Nat) (x size : Expr)
  | bin (op : Binary) (a b : Expr)
  | ite (q a b : Expr)
  | oracle (name : String) (arity : Nat) (a b d e f : Expr)

def sign (c : Bool) (w : Nat) (n : Int) : Int :=
  let b := BitVec.ofNat w n.toNat
  if c then signRead w b.toNat else b.toInt

theorem sign_eq (w : Nat) (x : Int) : sign true w x = sign false w x :=
  signed_value (BitVec.ofNat w x.toNat)

def append (c : Bool) (w : Nat) (m n : Int) : Int :=
  let l := BitVec.ofNat (64-w) m.toNat
  let r := BitVec.ofNat w n.toNat
  if c then ((l.toNat <<< w ||| r.toNat : Nat) : Int)
  else ((l ++ r).toNat : Int)

def eval (s : Frame) (c : Bool) : Expr → Int
  | .num n => n
  | .field f => if c then selected f s.word else (slice f s.word).toNat
  | .slice lo w _ a =>
    if c then pack w ((eval s c a).toNat >>> lo)
    else (BitVec.ofNat w ((eval s c a).toNat / 2^lo)).toNat
  | .join w a b => append c w (eval s c a) (eval s c b)
  | .signed w a => sign c w (eval s c a)
  | .extend w a b => (BitVec.ofInt (eval s c b).toNat (sign c w (eval s c a))).toNat
  | .bin op a b => binary c (eval s c a) (eval s c b) op
  | .ite q a b => if test (eval s c q) then eval s c a else eval s c b
  | .oracle key n a b d e f =>
    s.reply key ([eval s c a,eval s c b,eval s c d,eval s c e,eval s c f].take n)

theorem expression (s : Frame) (x : Expr) : eval s true x = eval s false x := by
  induction x with
  | num => rfl
  | field f => simp [eval,selected_eq]
  | slice lo w h a ih => simp [eval,ih,packed _ _ h,Nat.shiftRight_eq_div_pow]
  | join w a b ia ib => simp [eval,append,ia,ib,BitVec.toNat_append]
  | signed w a ih => rw [eval,eval,ih,sign_eq]
  | extend w a b ia ib => rw [eval,eval,ia,ib,sign_eq]
  | bin op a b ia ib => rw [eval,eval,ia,ib,short_circuit]
  | ite q a b iq ia ib => simp only [eval,iq,ia,ib]
  | oracle key n a b d e f ia ib id ie jf => simp only [eval,ia,ib,id,ie,jf]

structure Write where
  active : Expr
  value : Expr

abbrev Result := Option (Nat × Int)

/-- Read the source alternatives in reverse priority. The ordinal is
the zero-based position in the original history, including initializers. -/
def winner (s : Frame) : List Write → Nat → Result
  | [], _ => none
  | w::ws, i =>
    match winner s ws (i+1) with
    | some x => some x
    | none => if test (eval s false w.active) then some (i,eval s false w.value) else none

/-- Left-to-right emitted stores into one live local. -/
def stores (s : Frame) : List Write → Nat → Result → Result
  | [], _, previous => previous
  | w::ws, i, previous =>
    let cell := if test (eval s true w.active) then some (i,eval s true w.value) else previous
    stores s ws (i+1) cell

theorem transfer (s : Frame) (ws : List Write) (i : Nat) (prior : Result) :
    stores s ws i prior =
      match winner s ws i with | some x => some x | none => prior := by
  induction ws generalizing i prior with
  | nil => rfl
  | cons w ws ih =>
    rw [stores,ih,winner,expression,expression]
    cases winner s ws (i+1) <;> cases test (eval s false w.active) <;> rfl

theorem bounds (s : Frame) (ws : List Write) (i j : Nat) (v : Int)
    (h : winner s ws i = some (j,v)) : i ≤ j ∧ j < i+ws.length := by
  induction ws generalizing i with
  | nil => simp [winner] at h
  | cons w ws ih =>
    rw [winner] at h
    simp only [List.length_cons]
    cases e : winner s ws (i+1) with
    | some val =>
      simp only [e,Option.some.injEq] at h
      subst val
      have := ih _ e
      omega
    | none =>
      simp only [e] at h
      split at h <;> simp_all

/-- The winning slot indexes the original Sail history, even with a
nonzero first ordinal and inactive alternatives in the middle. -/
theorem winning_write (s : Frame) (ws : List Write) (i j : Nat) (v : Int)
    (h : winner s ws i = some (j,v)) :
    ∃ w, ws[j-i]? = some w ∧ test (eval s false w.active) = true ∧ eval s false w.value = v := by
  induction ws generalizing i with
  | nil => simp [winner] at h
  | cons w ws ih =>
    rw [winner] at h
    cases e : winner s ws (i+1) with
    | some val =>
      simp only [e,Option.some.injEq] at h
      subst val
      obtain ⟨x,hit,on,eq⟩ := ih _ e
      have := (bounds s ws (i+1) j v e).1
      refine ⟨x,?_,on,eq⟩
      rw [show j-i = j-(i+1)+1 by omega,List.getElem?_cons_succ]
      exact hit
    | none =>
      simp only [e] at h
      split at h
      · simp only [Option.some.injEq,Prod.mk.injEq] at h
        exact ⟨w,by simp [h.1],by assumption,h.2⟩
      · contradiction

def neg (x : Expr) := Expr.bin .eq x (.num 0)
def both (a b : Expr) := Expr.bin .conj a b

inductive Start where
  | plain (a : Expr)
  | pair (q a b : Expr)
  | triple (q a r b d : Expr)

def first : Start → List Write
  | .plain a => [⟨.num 1,a⟩]
  | .pair q a b => [⟨q,a⟩,⟨neg q,b⟩]
  | .triple q a r b d => [⟨q,a⟩,⟨both (neg q) r,b⟩,⟨both (neg q) (neg r),d⟩]

theorem complement (s : Frame) (q : Expr) :
    test (eval s false (neg q)) = !(test (eval s false q)) := by
  simp [neg,eval,binary]
  simp [test]
  apply Bool.eq_iff_iff.mpr
  simp

theorem together (s : Frame) (q r : Expr) :
    test (eval s false (both q r)) = (test (eval s false q) && test (eval s false r)) := by
  simp [both,eval,binary]

theorem written (s : Frame) (start : Start) (ws : List Write) :
    ∃ x, winner s (first start ++ ws) 0 = some x := by
  cases start with
  | plain a =>
    cases h : winner s ws 1 <;> simp [first,winner,h,eval,test]
  | pair q a b =>
    cases h : winner s ws 2 <;> cases k : test (eval s false q) <;>
      simp [first,winner,h,complement,k]
  | triple q a r b d =>
    cases h : winner s ws 3 <;> cases k : test (eval s false q) <;>
      cases m : test (eval s false r) <;> simp [first,winner,h,together,complement,k,m]

inductive Kind where
  | integer | boolean | enum (name : String) | bits (width : Expr)

def result (s : Frame) (c : Bool) (value : Int) : Kind → Argument Unit
  | .integer => .number value
  | .boolean => .boolVal (test value)
  | .enum name => .tag name value.toNat
  | .bits width => .word (eval s c width).toNat value.toNat

structure Trace where
  gated : Bool
  kind : Kind
  start : Start
  tail : List Write

def Trace.events (t : Trace) := first t.start ++ t.tail

def observe (s : Frame) (c : Bool) (t : Trace) : Option (Nat × Argument Unit) := do
  guard (!t.gated || s.passed)
  let (j,v) ← if c then stores s t.events 0 none else winner s t.events 0
  return (j,result s c v t.kind)

theorem terminal (s : Frame) (t : Trace) (reached : (!t.gated || s.passed) = true) :
    ∃ j v, j < t.events.length ∧ ∀ c, observe s c t = some (j,v) := by
  obtain ⟨⟨i,x⟩,h⟩ := written s t.start t.tail
  change winner s t.events 0 = some (i,x) at h
  have lim := (bounds s t.events 0 i x h).2
  refine ⟨i,result s false x t.kind,by omega,?_⟩
  intro c
  have kind : result s true x t.kind = result s false x t.kind := by
    cases t.kind <;> simp [result,expression]
  cases c <;> simp [observe,guard,reached,transfer,h,kind]

theorem equal (s : Frame) (t : Trace) : observe s true t = observe s false t := by
  cases h : (!t.gated || s.passed) with
  | false => simp [observe,guard,h] <;> rfl
  | true =>
    obtain ⟨_,_,_,eq⟩ := terminal s t h
    rw [eq,eq]

/-- A compiler may elide only a test known true after every earlier miss. -/
def matched (n : Nat) (p : Nat × Nat) := n &&& p.1 == p.2

def exhaustive (width : Nat) (earlier : List (Nat × Nat)) (last : Nat × Nat) : Bool :=
  (List.range (2^width)).all fun n => earlier.any (matched n) || matched n last

theorem residual (width n : Nat) (earlier : List (Nat × Nat)) (last : Nat × Nat)
    (h : exhaustive width earlier last = true) (lt : n < 2^width)
    (miss : earlier.any (matched n) = false) : matched n last = true := by
  have pick := List.all_eq_true.mp h n (List.mem_range.mpr lt)
  simpa [miss] using pick

#print axioms residual
#print axioms short_circuit
#print axioms sign_eq
#print axioms expression
#print axioms transfer
#print axioms bounds
#print axioms winning_write
#print axioms complement
#print axioms together
#print axioms written
#print axioms terminal
#print axioms equal
end NiuePay.ExecutionWrites
