import Std

/- Structured control in rules 2. The state type includes the local frame
and the part of the world that can change during a call. Changing the
choice of state or of primitive transitions does not change the rules. -/
namespace Makoto.S1

structure Fault where
  item : Nat
  site : Nat
  kind : String
  ordinal : Nat := 1
  deriving DecidableEq

variable {S V : Type}

/-- An atomic transition can be nondeterministic. The operational relation
is independent of the rule used at this instruction. Establishing the rule
requires progress and checking *every* outcome, including faults. -/
structure Op (S : Type) where
  run : S → Except Fault S → Prop
  domain : S → Prop
  post : S → S → Prop
  valid : ∀ s, domain s →
    (∃ t, run s (.ok t)) ∧ ∀ r, run s r → ∃ t, r = .ok t ∧ post s t

def Op.checked (f : S → Except Fault S) : Op S where
  run s r := f s = r
  domain s := ∃ t, f s = .ok t
  post s t := f s = .ok t
  valid := by
    rintro s ⟨t,h⟩
    exact ⟨⟨t,h⟩, fun _ r => ⟨t,r.symm.trans h,h⟩⟩

structure Order (S : Type) where
  less : S → S → Prop
  wf : WellFounded less

def measureOrder (f : S → Nat) : Order S := ⟨_, (measure f).wf⟩

inductive Code (S V : Type) where
  | skip
  | act (op : Op S)
  | check (assertion : S → Prop)
  | abort (id : Fault)
  | ret (value : S → V)
  | brk (depth : Nat)
  | cont (depth : Nat)
  | seq (first rest : Code S V)
  | branch (test : S → Bool) (yes no : Code S V)
  | loop (invariant : S → Prop) (order : Order S) (round : Code S V)
  | call (id : Nat) (enter : S → S) (resume : S → S → V → S)

/-- Run the head before testing, even in the last iteration. A false
test exits from the state *after* the head. -/
def Code.whileDo (head : Code S V) (test : S → Bool) (body : Code S V)
    (inv : S → Prop) (order : Order S) : Code S V :=
  .loop inv order (.seq head (.branch test body (.brk 0)))

def Code.switch (miss : Fault) : List ((S → Bool) × Code S V) → Code S V
  | [] => .abort miss
  | (test,arm) :: rest => .branch test arm (switch miss rest)

structure Function (S V : Type) where
  body : Code S V
  pre : S → Prop
  post : S → S → V → Prop
  total : Bool

structure Program (S V : Type) where
  lookup : Nat → Function S V
  order : Order (Nat × S)

inductive Flow (V : Type) where
  | next
  | ret (value : V)
  | brk (depth : Nat)
  | cont (depth : Nat)
  | fault (id : Fault)
  | cut

def back : Flow V → Bool
  | .next | .cont 0 => true
  | _ => false

def unwind : Flow V → Flow V
  | .brk 0 => .next
  | .brk (n+1) => .brk n
  | .cont (n+1) => .cont n
  | other => other

def escape (id : Nat) : Flow V → Flow V
  | .fault f => .fault f
  | .cut => .cut
  | _ => .fault ⟨id,0,"missing-return",0⟩

/-- All finite observations, including prefixes of diverging executions.
The final Prop records assertions and pre-head invariants. Their truth
never selects a branch, blocks execution, or prevents a later fault. -/
inductive Run (p : Program S V) : Code S V → S → S → Flow V → Prop → Prop where
  | cut {s : S} {c : Code S V} : Run p c s s .cut True
  | skip {s : S} : Run p .skip s s .next True
  | act {s t : S} {op : Op S} (h : op.run s (.ok t)) : Run p (.act op) s t .next True
  | error {s : S} {op : Op S} {e : Fault} (h : op.run s (.error e)) : Run p (.act op) s s (.fault e) True
  | check {s : S} {a : S → Prop} : Run p (.check a) s s .next (a s)
  | abort {s : S} {e : Fault} : Run p (.abort e) s s (.fault e) True
  | ret {s : S} {v : S → V} : Run p (.ret v) s s (.ret (v s)) True
  | brk {s : S} {n : Nat} : Run p (.brk n) s s (.brk n) True
  | cont {s : S} {n : Nat} : Run p (.cont n) s s (.cont n) True
  | seq {s t u : S} {a b : Code S V} {x : Flow V} {g h : Prop} (first : Run p a s t .next g) (rest : Run p b t u x h) :
      Run p (.seq a b) s u x (g ∧ h)
  | stop {s t : S} {a b : Code S V} {x : Flow V} {g : Prop} (first : Run p a s t x g) (stop : x ≠ .next) :
      Run p (.seq a b) s t x g
  | yes {s t : S} {a b : Code S V} {x : Flow V} {g : Prop} {test : S → Bool} (cond : test s = true) (arm : Run p a s t x g) :
      Run p (.branch test a b) s t x g
  | no {s t : S} {a b : Code S V} {x : Flow V} {g : Prop} {test : S → Bool} (cond : test s = false) (arm : Run p b s t x g) :
      Run p (.branch test a b) s t x g
  | repeatRound {s t u : S} {a : Code S V} {x y : Flow V} {g h : Prop} {inv : S → Prop} {ord : Order S} (round : Run p a s t x g) (again : back x = true)
      (rest : Run p (.loop inv ord a) t u y h) :
      Run p (.loop inv ord a) s u y (inv s ∧ g ∧ h)
  | leave {s t : S} {a : Code S V} {x : Flow V} {g : Prop} {inv : S → Prop} {ord : Order S} (round : Run p a s t x g) (stop : back x = false) :
      Run p (.loop inv ord a) s t (unwind x) (inv s ∧ g)
  | call {s t : S} {g : Prop} {id : Nat} {enter : S → S} {resume : S → S → V → S} {v : V} (child : Run p (p.lookup id).body (enter s) t (.ret v) g) :
      Run p (.call id enter resume) s (resume s t v) .next g
  | propagate {s t : S} {x : Flow V} {g : Prop} {id : Nat} {enter : S → S} {resume : S → S → V → S} (child : Run p (p.lookup id).body (enter s) t x g)
      (stop : ∀ v, x ≠ .ret v) :
      Run p (.call id enter resume) s t (escape id x) g

/-- A termination tree must cover every possible successor of each
instruction. It need not give one uniform fuel bound for all choices. -/
inductive Terminates (p : Program S V) : Code S V → S → Prop where
  | skip {s : S} : Terminates p .skip s
  | act {s : S} {op : Op S} (enabled : ∃ r, op.run s r) : Terminates p (.act op) s
  | check {s : S} {a : S → Prop} : Terminates p (.check a) s
  | abort {s : S} {e : Fault} : Terminates p (.abort e) s
  | ret {s : S} {v : S → V} : Terminates p (.ret v) s
  | brk {s : S} {n : Nat} : Terminates p (.brk n) s
  | cont {s : S} {n : Nat} : Terminates p (.cont n) s
  | seq {s : S} {a b : Code S V} (first : Terminates p a s)
      (rest : ∀ t g, Run p a s t .next g → Terminates p b t) :
      Terminates p (.seq a b) s
  | yes {s : S} {a b : Code S V} {test : S → Bool} (cond : test s = true) (arm : Terminates p a s) : Terminates p (.branch test a b) s
  | no {s : S} {a b : Code S V} {test : S → Bool} (cond : test s = false) (arm : Terminates p b s) : Terminates p (.branch test a b) s
  | loop {s : S} {a : Code S V} {inv : S → Prop} {ord : Order S} (round : Terminates p a s)
      (rest : ∀ t x g, Run p a s t x g → back x = true → Terminates p (.loop inv ord a) t) :
      Terminates p (.loop inv ord a) s
  | call {s : S} {id : Nat} {enter : S → S} {resume : S → S → V → S} (child : Terminates p (p.lookup id).body (enter s)) :
      Terminates p (.call id enter resume) s

end Makoto.S1
