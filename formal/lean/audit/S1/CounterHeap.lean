import BorrowSequenceDemo
import CombinedPrefix

/-! One dispatch may choose any permitted writeback ordering. Each
    result comes from the four-level borrower graph. Idempotence follows
    from the exact readback, including bytes sourced from the other pair. -/
namespace Makoto.S1.Counter
open Loans Loans.Nested Loans.Nested.Borrow Fixture Example
open Sequence (Allowed Orders)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def input (x y u v : Row) : Value := .array [payload x y,payload u v]
def output (x y u v : Row) : Value := .array [payload x y,Sequence.Demo.updated y u v]

def Present (a : Value) := ∃ x y u v, a = input x y u v
def Updated (a b : Value) := ∃ x y u v, a = input x y u v ∧ b = output x y u v

def root (a : Value) : Frame
  | 0 => some a
  | _+1 => none

def deliver (o : Orders) (a : Value) :=
  (Sequence.simulate Sequence.Demo.good o 4 8 (root a)).bind (· 0)

variable {a b c : Value} {o : Orders}

theorem Updated.valid (h : Updated a b) : Present b := by
  obtain ⟨x,y,u,v,_,rfl⟩ := h
  exact ⟨x,y,{u with a := y.flag,c := 8,flag := 9},{v with a := y.flag,b := 8,flag := 9},rfl⟩

theorem Updated.stable (h : Updated a b) : Updated b b := by
  obtain ⟨x,y,u,v,_,rfl⟩ := h
  exact ⟨x,y,{u with a := y.flag,c := 8,flag := 9},{v with a := y.flag,b := 8,flag := 9},rfl,rfl⟩

theorem Updated.actual (h : Updated a b) (legal : Allowed o) :
    deliver o a = some b := by
  obtain ⟨x,y,u,v,rfl,rfl⟩ := h
  obtain ⟨t,_,wrote,_,all⟩ := Sequence.Demo.output x y u v
  unfold deliver
  rw [show root (input x y u v) = outerInput x y u v by funext i; cases i <;> rfl,
      all o legal]
  exact wrote

theorem Updated.unique (first : Updated a b) (second : Updated a c) : b = c :=
  Option.some.inj ((first.actual Sequence.ordinary).symm.trans (second.actual Sequence.ordinary))

theorem Updated.next (first : Updated a b) (second : Updated b c) : Updated a c :=
  first.stable.unique second ▸ first

theorem Present.writes (h : Present a) : ∃ b, Updated a b := by
  obtain ⟨x,y,u,v,rfl⟩ := h
  exact ⟨_,x,y,u,v,rfl,rfl⟩

structure State where
  n : Nat
  left : Nat
  total : Nat
  heap : Value

def dispatch (o : Orders) (s : State) : Except Fault State :=
  match deliver o s.heap with
  | some b => .ok {s with heap := b}
  | none => .error ⟨8,0,"dispatch",1⟩

def Reply (s t : State) := ∃ b, Updated s.heap b ∧ t = {s with heap := b}

def write : Op State where
  run s r := ∃ o, Allowed o ∧ dispatch o s = r
  domain s := Present s.heap
  post := Reply
  valid := by
    intro s h
    obtain ⟨b,after⟩ := Present.writes h
    refine ⟨⟨{s with heap := b},_,Sequence.ordinary,?_⟩,?_⟩
    · simp [dispatch,after.actual Sequence.ordinary]
    · rintro r ⟨order,legal,rfl⟩
      exact ⟨{s with heap := b},by simp [dispatch,after.actual legal],b,after,rfl⟩

theorem linked {s t : State} (before : Present s.heap) :
    write.run s (.ok t) ↔ Reply s t := by
  constructor
  · intro h
    obtain ⟨_,eq,good⟩ := (write.valid s before).2 _ h
    cases eq
    exact good
  · rintro ⟨b,h,rfl⟩
    exact ⟨_,Sequence.ordinary,by simp [dispatch,h.actual Sequence.ordinary]⟩

#print axioms Updated.next
#print axioms linked
end Makoto.S1.Counter
