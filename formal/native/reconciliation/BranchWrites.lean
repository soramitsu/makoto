import BranchTransfer

/-! The two revision-sensitive operations on Branchtypetaken. The
normal continuation is derived only if CheckResetCatch returns. On the
exception edge the evaluator stops before the assignment and before the
instruction. The catch itself is an external operation. -/
namespace NiuePay.BranchWrites
open BranchHelper
set_option autoImplicit false
set_option maxHeartbeats 3000000

inductive Dest where
  | global | localVar
  deriving DecidableEq

structure Code where
  hint : Bool
  reset : Dest
  deriving DecidableEq

def Code.toModel (p : Code) (rows : List Route) : Model :=
  ⟨rows,p.hint,decide (p.reset = .global)⟩

structure Store where
  reg : Kind
  tmp : Kind
  deriving DecidableEq

inductive Event where
  | check | fault | clear | localWrite | hint (k : Kind)
  deriving DecidableEq

structure Exit where
  value : Store
  events : List Event
  stopped : Bool
  deriving DecidableEq

/-- Source semantics, with a lexical destination for the reset write. -/
def source (p : Code) (s : Store) (caught : Bool) (arg : Option Kind) : Exit := Id.run do
  let mut v := s
  let mut events : List Event := []
  if s.reg = .reset then
    events := [.check]
    if caught then return ⟨v,[.check,.fault],true⟩
    match p.reset with
    | .global =>
      v := {v with reg := .unknown}
      events := events ++ [.clear]
    | .localVar =>
      v := {v with tmp := .unknown}
      events := events ++ [.localWrite]
  if let some k := arg then
    if p.hint then
      v := {v with reg := k}
      events := events ++ [.hint k]
  return ⟨v,events,false⟩

/-- Target control flow. An exception takes the exit instead of jumping
to either the reset assignment or the following instruction. -/
def finish (enabled : Bool) (arg : Option Kind) (v : Store) (events : List Event) : Exit :=
  match enabled,arg with
  | true,some k => ⟨⟨k,v.tmp⟩,events ++ [.hint k],false⟩
  | _,_ => ⟨v,events,false⟩

def compiled (p : Code) (s : Store) (raised : Bool) (arg : Option Kind) : Exit :=
  let test := s.reg == .reset
  if test then
    if raised then ⟨s,[.check,.fault],true⟩
    else if p.reset = .global then
      finish p.hint arg ⟨.unknown,s.tmp⟩ [.check,.clear]
    else
      finish p.hint arg ⟨.reset,.unknown⟩ [.check,.localWrite]
  else finish p.hint arg s []

theorem agree (p : Code) (s : Store) (caught : Bool) (arg : Option Kind) :
    source p s caught arg = compiled p s caught arg := by
  rcases p with ⟨h,d⟩
  rcases s with ⟨k,t⟩
  cases k <;> cases h <;> cases d <;> cases caught <;> cases arg <;> rfl

theorem abort (p : Code) (localValue : Kind) (arg : Option Kind) :
    compiled p ⟨.reset,localValue⟩ true arg =
      ⟨⟨.reset,localValue⟩,[.check,.fault],true⟩ := by rfl

def argument : Request → Option Kind
  | .fall => none
  | .branch _ k => some k

theorem normal (p : Code) (rows : List Route) (cfg : Config)
    (s : State) (tmp : Kind) (q : Request) {v : Result}
    (ran : step (p.toModel rows) cfg s q = some v) :
    let out := compiled p ⟨s.kind,tmp⟩ false (argument q)
    out.stopped = false ∧ out.value.reg = v.state.kind := by
  cases q with
  | fall =>
    rw [step] at ran
    cases ran
    rcases p with ⟨h,d⟩
    cases k : s.kind <;> cases d <;> cases h <;> exact ⟨rfl,rfl⟩
  | branch a kind =>
    rw [step] at ran
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ran
    cases eq
    rcases p with ⟨h,d⟩
    cases k : s.kind <;> cases d <;> cases h <;> exact ⟨rfl,rfl⟩

/-- Each differing write can be detected on its own. The first input
never enters reset. The second never executes a hint. -/
theorem distinguish {p q : Code}
    (first : (source p ⟨.direct,.unknown⟩ false (some .call)).value.reg =
      (compiled q ⟨.direct,.unknown⟩ false (some .call)).value.reg)
    (second : (source p ⟨.reset,.direct⟩ false none).value.reg =
      (compiled q ⟨.reset,.direct⟩ false none).value.reg) : p = q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases first <;> cases second <;> rfl

#print axioms agree
#print axioms abort
#print axioms normal
#print axioms distinguish
end NiuePay.BranchWrites
