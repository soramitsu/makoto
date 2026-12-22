import Std

/- A cooperative task is a generic stack and the scheduling metadata of
   makoto-interp. A finished task has exactly one result. The stack
   stores any blocked destination, for use by the resume callback. -/
namespace Makoto.S1.Cooperative
set_option autoImplicit false

inductive Wait where
  | ready
  | park (deadline : Option Nat)
  | sleep (deadline : Nat)
  | join (target : Nat)
  deriving DecidableEq, Repr

structure Meta (V : Type) where
  id : Nat
  wait : Wait := .ready
  wake : Option V := none
  permit : Bool := false
  cancelled : Bool := false
  detached : Bool := false
  result : Option V := none
  deriving Repr

structure Thread (K V : Type) where
  status : Meta V
  continuation : K

structure Codes (V : Type) where
  ok : V
  cancelled : V
  timeout : V

def never : Nat := 2^64 - 1

variable {K V : Type}

def Meta.woken (m : Meta V) (x : V) : Meta V := {m with wait := .ready, wake := some x}

def cancel (code : Codes V) (m : Meta V) :=
  let t := {m with cancelled := true}
  match m.wait with
  | .park _ | .sleep _ => t.woken code.cancelled
  | _ => t

def unpark (code : Codes V) (m : Meta V) :=
  if m.result.isSome then m else
  match m.wait with
  | .park _ => m.woken code.ok
  | _ => {m with permit := true}

def park (code : Codes V) (now d : Nat) (m : Meta V) : Meta V × Option V :=
  if m.cancelled then (m,some code.cancelled)
  else if m.permit then ({m with permit := false},some code.ok)
  else if d ≠ never ∧ d ≤ now then (m,some code.timeout)
  else ({m with wait := .park (if d = never then none else some d)},none)

def sleep (code : Codes V) (now d : Nat) (relative : Bool) (m : Meta V) :
    Meta V × Option V :=
  let deadline := if relative then min never (now + d) else d
  if m.cancelled then (m,some code.cancelled)
  else if deadline ≤ now then (m,some code.ok)
  else ({m with wait := .sleep deadline},none)

def resume (deliver : K → V → K) (t : Thread K V) : Thread K V :=
  ⟨{t.status with wake := none},match t.status.wake with
    | some v => deliver t.continuation v
    | none => t.continuation⟩

theorem exactlyOnce (deliver : K → V → K) (t : Thread K V) :
    resume deliver (resume deliver t) = resume deliver t := by
  cases t
  rfl

theorem wakeFrame (deliver : K → V → K) (t : Thread K V) (v : V) :
    resume deliver {t with status := t.status.woken v} =
      ⟨{t.status with wait := .ready, wake := none},deliver t.continuation v⟩ := rfl

def Clean (m : Meta V) : Prop :=
  match m.wait with
  | .ready => True
  | .park _ => m.cancelled = false ∧ m.permit = false ∧ m.wake = none ∧ m.result = none
  | .sleep _ => m.cancelled = false ∧ m.wake = none ∧ m.result = none
  | .join _ => m.wake = none ∧ m.result = none

def Active (m : Meta V) : Prop := m.wait = .ready ∧ m.wake = none ∧ m.result = none

theorem immediate (c : Codes V) (m : Meta V) (cancelled : m.cancelled)
    (now d : Nat) (r : Bool) :
    park c now d m = (m,some c.cancelled) ∧ sleep c now d r m = (m,some c.cancelled) := by
  simp [park,sleep,cancelled]

theorem blocked (c : Codes V) (m : Meta V) (now d : Nat) :
    (park c now d m).2 = none ↔
    m.cancelled = false ∧ m.permit = false ∧ (d = never ∨ now < d) := by
  unfold park
  (repeat' split) <;> simp_all <;> omega

theorem permitFirst (c : Codes V) (m : Meta V) (live : Active m)
    (h : m.cancelled = false) (now d : Nat) :
    park c now d (unpark c (unpark c m)) = ({m with permit := false},some c.ok) := by
  obtain ⟨r,_,u⟩ := live
  simp [park,unpark,r,u,h]

/-- First wake wins. Cancellation after delivery of an unpark does not
    overwrite its return value. The following blocking call sees cancellation. -/
theorem wakeRace (c : Codes V) (m : Meta V) (d : Option Nat)
    (waiting : m.wait = .park d) (valid : Clean m) :
    (cancel c (unpark c m)).wake = some c.ok ∧
    (cancel c (unpark c m)).cancelled = true ∧
    (unpark c (cancel c m)).wake = some c.cancelled ∧
    (unpark c (cancel c m)).permit = true := by
  simp [Clean,waiting] at valid
  simp [unpark,cancel,waiting,valid.2.2.2,Meta.woken]

theorem joinUninterruptible (c : Codes V) (m : Meta V) (i : Nat)
    (waiting : m.wait = .join i) :
    (cancel c m).wait = .join i ∧ (cancel c m).cancelled ∧ (cancel c m).wake = m.wake := by
  simp [cancel,waiting]

/-- Events for a single identity. The resume event clears the destination
    once the frame has been delivered. A timed wake and a joined worker
    also resume through the same delivery point. -/
inductive Event (V : Type) where
  | request | signal | deliver | detach
  | parking (now d : Nat)
  | sleeping (now d : Nat) (relative : Bool)
  | joining (i : Nat)
  | wake (v : V)

inductive Change (c : Codes V) : Meta V → Event V → Meta V → Prop where
  | request (m) : Change c m .request (cancel c m)
  | signal (m) : Change c m .signal (unpark c m)
  | detach (m) : Change c m .detach {m with detached := true}
  | deliver (m) (r : m.wait = .ready) : Change c m .deliver {m with wake := none}
  | parking (m) (a : Active m) (n d) : Change c m (.parking n d) (park c n d m).1
  | sleeping (m) (a : Active m) (n d r) : Change c m (.sleeping n d r) (sleep c n d r m).1
  | joining (m) (a : Active m) (i) : Change c m (.joining i) {m with wait := .join i}
  | wake (m : Meta V) (v) : Change c m (.wake v) (m.woken v)

def Stable (a b : Meta V) :=
  b.id = a.id ∧ b.result = a.result ∧ (a.cancelled → b.cancelled) ∧
  (a.detached → b.detached)

theorem changes {c : Codes V} {m t : Meta V} {e : Event V}
    (h : Change c m e t) (ok : Clean m) : Clean t ∧ Stable m t := by
  cases h with
  | request => cases hw : m.wait <;> simp [Clean,cancel,hw,Stable,Meta.woken] at * <;> assumption
  | signal =>
    unfold unpark
    split
    · simp [ok,Stable]
    · cases hw : m.wait <;> simp [Clean,hw,Stable,Meta.woken] at * <;> assumption
  | detach => cases hw : m.wait <;> simp [Clean,hw,Stable] at * <;> assumption
  | deliver r => simp [Clean,r,Stable]
  | parking a n d =>
    obtain ⟨r,v,u⟩ := a
    unfold park
    (repeat' split) <;> simp_all [Clean,Stable]
  | sleeping a n d rel =>
    obtain ⟨r,v,u⟩ := a
    simp only [sleep]
    (repeat' split) <;> simp_all [Clean,Stable]
  | joining a i => simp [Clean,Stable,a.2.1,a.2.2]
  | wake v => simp [Clean,Stable,Meta.woken]

inductive History (c : Codes V) : Meta V → List (Event V) → Meta V → Prop where
  | nil (m) : History c m [] m
  | step {a b z e es} : Change c a e b → History c b es z → History c a (e::es) z

theorem sticky {c : Codes V} {m t : Meta V} {es : List (Event V)}
    (h : History c m es t) (ok : Clean m) :
    Clean t ∧ Stable m t ∧ (Event.request ∈ es → t.cancelled) := by
  induction h with
  | nil m => simp [Stable,ok]
  | @step a b z e es h _ ih =>
    obtain ⟨clean,abo,abr,abc,abd⟩ := changes h ok
    obtain ⟨last,bzo,bzr,bzc,bzd,rest⟩ := by
      simpa only [Stable,and_assoc] using ih clean
    refine ⟨last,⟨bzo.trans abo,bzr.trans abr,bzc ∘ abc,bzd ∘ abd⟩,?_⟩
    intro mem
    rcases List.mem_cons.mp mem with head | tail
    · subst e
      cases h with
      | request => apply bzc; cases hw : a.wait <;> simp [cancel,hw,Meta.woken]
    · exact rest tail

#print axioms exactlyOnce
#print axioms wakeFrame
#print axioms immediate
#print axioms blocked
#print axioms permitFirst
#print axioms wakeRace
#print axioms joinUninterruptible
#print axioms changes
#print axioms sticky
end Makoto.S1.Cooperative

