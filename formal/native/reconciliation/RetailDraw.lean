import Std

/-! The deterministic receipt stream in the measured Rust retail fixture.
The cursor contains the state before a draw. The multiplied output is
consulted for the next choice and never fed back into the cursor. -/
namespace NiuePay.RetailDraw
set_option autoImplicit false

def seed : Nat := 0x0123456789abcdef

def next (x : Nat) : Nat :=
  let x := x ^^^ (x >>> 12)
  let x := x ^^^ ((x <<< 25) % 18446744073709551616)
  x ^^^ (x >>> 27)

def bits (x : Nat) : Nat := (x*0x2545f4914f6cdd1d) % 18446744073709551616

def transition (x : BitVec 64) : BitVec 64 :=
  let x := x ^^^ (x >>> 12)
  let x := x ^^^ (x <<< 25)
  x ^^^ (x >>> 27)

inductive Receipt where
  | maintenance (due paid : Nat)
  | payment (count paid : Nat)

def fee (k : Nat) :=
  if k = 0 then 100 else if k = 1 then 200 else if k = 2 then 300 else if k = 3 then 500 else 1000

/-- Waived maintenance takes a fourth draw, including when the amount
paid turns out to be zero. All other receipts consume exactly three. -/
def sample (x : Nat) : Nat × Receipt :=
  let a := next x
  let b := next a
  let c := next b
  if bits a % 5 = 0 then
    let due := fee (bits b % 5)
    if bits c % 10 = 0 then (next c,.maintenance due (bits (next c) % due))
    else (c,.maintenance due due)
  else
    let count := bits b % 3 + 1
    (c,.payment count (if bits c % 3 = 0 then 0 else count*10))

structure State where
  cursor : Nat
  maintenance : Nat
  scheduled : Nat
  received : Nat
  forgiven : Nat
  payments : Nat
  qualifying : Nat
  credited : Nat

def initial : State := ⟨seed,0,0,0,0,0,0,0⟩

def credit (s : State) (cursor : Nat) : Receipt → State
  | .maintenance due paid =>
    ⟨cursor,s.maintenance+1,s.scheduled+due,s.received+paid,s.forgiven+(due-paid),
      s.payments,s.qualifying,s.credited⟩
  | .payment count paid =>
    ⟨cursor,s.maintenance,s.scheduled,s.received,s.forgiven,s.payments+1,
      s.qualifying+count,s.credited+paid⟩

def step (s : State) : State :=
  let r := sample s.cursor
  credit s r.1 r.2

private def iter {α : Type} (f : α → α) (n : Nat) : α → α :=
  Nat.rec (fun s => s) (fun _ g s => g (f s)) n

private theorem stride {α : Type} (f : α → α) (n : Nat) (s : α) :
    iter f (n+1) s = iter f n (f s) := rfl

private theorem compose {α : Type} (f : α → α) (n k : Nat) (s : α) :
    iter f (n+k) s = iter f k (iter f n s) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add, stride, stride]
    exact ih (f s)

def walk (n : Nat) := iter step n

theorem advance (n : Nat) (s : State) : walk (n+1) s = walk n (step s) := stride step n s

theorem append (n k : Nat) (s : State) :
    walk (n+k) s = walk k (walk n s) := compose step n k s

theorem join {n k : Nat} {s u v : State} (first : walk n s = u) (second : walk k u = v) :
    walk (n+k) s = v := by rw [append,first,second]

/-- Intermediate states in a generated certificate are proposals. Each
chunk checks the entire cursor and all seven totals by kernel reduction. -/
def equal (a b : State) : Bool :=
  a.cursor == b.cursor && a.maintenance == b.maintenance && a.scheduled == b.scheduled &&
  a.received == b.received && a.forgiven == b.forgiven && a.payments == b.payments &&
  a.qualifying == b.qualifying && a.credited == b.credited

theorem checked {a b : State} (ok : equal a b = true) : a = b := by
  cases a
  cases b
  simp only [equal, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := ok
  rfl

/-- Keep large reductions behind a named relation. This prevents the
elaborator from unfolding the entire walk when comparing adjacent proof
indices. The relation itself contains the complete equality. -/
structure Span (n : Nat) (s t : State) : Prop where
  runs : walk n s = t

theorem verify {n : Nat} {s t : State} (ok : equal (walk n s) t = true) : Span n s t :=
  ⟨checked ok⟩

theorem combine {n k : Nat} {s u v : State} (first : Span n s u) (second : Span k u v) :
    Span (n+k) s v := ⟨join first.runs second.runs⟩

#print axioms advance
#print axioms append
#print axioms join
#print axioms checked
#print axioms verify
#print axioms combine
end NiuePay.RetailDraw
