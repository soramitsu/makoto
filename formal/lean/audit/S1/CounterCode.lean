import CounterHeap

/-! The counter calls the decrement helper, which calls dispatch.
    The remaining paths may make further dispatches, branch, enter
    a single-pass inner loop or continue the outer loop. -/
namespace Makoto.S1.Counter
set_option autoImplicit false
set_option maxHeartbeats 5000000

abbrev Body := Code State (Option Nat)
abbrev Model := Program State (Option Nat)
abbrev Goal := Post State (Option Nat)

inductive Fragment where
  | done
  | send (rest : Fragment)
  | choice (yes no rest : Fragment)
  | window (rest : Fragment)
  | again

structure Shape where
  first : Bool
  tail : Fragment

def positive (s : State) := decide (0 < s.left)
def active (s : State) := decide (0 < s.n)
def call : Body := .call 8 id (fun _ t _ => t)
def helper : Body :=
  .call 10 (fun s => {s with n := s.left})
    (fun s t v => {s with heap := t.heap,left := v.getD 0})

def single : Body := .branch active (.branch positive (.seq call .skip) (.cont 0)) .skip

def emit : Fragment → Body
  | .done => .skip
  | .send rest => .seq call (emit rest)
  | .choice yes no rest => .seq (.branch positive (emit yes) (emit no)) (emit rest)
  | .window rest => .seq single (emit rest)
  | .again => .cont 0

def start (s : State) := {s with left := s.n,total := 0}
def increment (s : State) := {s with total := s.total+1}
def set (f : State → State) : Body := .act (Op.checked fun s => .ok (f s))

def invariant (n : Nat) (a : Value) (s : State) :=
  s.n = n ∧ n ≤ 255 ∧ s.total + s.left = n ∧ Present s.heap ∧
    (s.heap = a ∨ Updated a s.heap)

def update (f : Fragment) : Body :=
  .seq helper (.seq (.check fun s => s.total+1 < 2^16)
    (.seq (set increment) (emit f)))

def count (h : Shape) (n : Nat) (a : Value) : Body :=
  .seq (if h.first then call else .skip)
    (.seq (set start)
      (.seq (.whileDo .skip positive (update h.tail) (invariant n a) (measureOrder State.left))
        (.seq call (.ret fun s => some s.total))))

def entry (n : Nat) (a : Value) (s : State) :=
  s.n = n ∧ n ≤ 255 ∧ s.heap = a ∧ Present a

def ensure (n : Nat) (a : Value) (t : State) (v : Option Nat) :=
  t.n = n ∧ t.total = n ∧ t.left = 0 ∧ v = some n ∧ Updated a t.heap

def dispatchFn : Function State (Option Nat) where
  body := .seq (.act write) (.ret fun _ => none)
  pre s := Present s.heap
  post s t v := Reply s t ∧ v = none
  total := true

def stepFn : Function State (Option Nat) where
  body := .seq call (.seq (.check fun s => 0 < s.n) (.ret fun s => some (s.n-1)))
  pre s := 0 < s.n ∧ s.n ≤ 255 ∧ Present s.heap
  post s t v := Reply s t ∧ v = some (s.n-1)
  total := true

def countFn (h : Shape) (n : Nat) (a : Value) : Function State (Option Nat) where
  body := count h n a
  pre := entry n a
  post _ := ensure n a
  total := true

def rank : Nat → Nat
  | 9 => 2
  | 10 => 1
  | _ => 0

def program (h : Shape) (n : Nat) (a : Value) : Model where
  lookup
    | 8 => dispatchFn
    | 9 => countFn h n a
    | 10 => stepFn
    | _ => ⟨.skip,fun _ => False,fun _ _ _ => False,true⟩
  order := measureOrder fun pair => rank pair.1

variable {h : Shape} {n : Nat} {a : Value} {s initial : State} {q : Goal} {i : Nat}

theorem send (can : rank 8 < rank i) (valid : Present s.heap)
    (next : ∀ b, Updated s.heap b → q {s with heap := b} .next) :
    wp (program h n a) (i,initial) call q s := by
  refine ⟨valid,fun _ => ⟨rfl,can⟩,?_⟩
  rintro t v ⟨⟨b,after,rfl⟩,_⟩
  exact next b after

theorem assign {caller : Nat × State} {p : Model} {f : State → State}
    (next : q (f s) .next) : wp p caller (set f) q s := by
  refine ⟨⟨_,rfl⟩,?_⟩
  intro t post
  cases post
  exact next

theorem dispatchGoal (ok : dispatchFn.pre s) :
    wp (program h n a) (8,s) dispatchFn.body (returns dispatchFn s) s :=
  ⟨ok,fun _ reply => ⟨reply,rfl⟩⟩

theorem stepGoal (ok : stepFn.pre s) :
    wp (program h n a) (10,s) stepFn.body (returns stepFn s) s := by
  rw [stepFn,wp]
  exact send (by decide) ok.2.2 fun b reply => ⟨ok.1,⟨b,reply,rfl⟩,rfl⟩

#print axioms stepGoal
end Makoto.S1.Counter
