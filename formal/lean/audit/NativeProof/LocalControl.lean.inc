import LocalFlags
import LocalCode

/-!
Control projection for the direct C helpers. Registers 1, 2 and 3 are
old, error and r in the caller. Helper n uses 100*n+i for vi, with
slot 0 for its return and slot 99 for the growth status. A result
has an inner option tag only on the success arm.
-/
namespace NativeProof.LocalControl
open LocalFlags (Flags)
open LocalCode (Instr)

inductive Expr where
  | insert | remove | hit | search | grow
  | bit (b : Bool)
  | load (i : Nat)
  | neg (i : Nat)
  | one (i : Nat)
  | tag (i : Nat)
  | wrap (i : Nat)
  | payload (i : Nat)
  | whenOk (error result : Nat)
  deriving DecidableEq, Repr

inductive Tree where
  | put (dst : Nat) (rhs : Expr) (next : Tree)
  | branch (site : Nat) (test : Expr) (yes no : Tree)
  | sample (instruction : Instr) (next : Tree)
  | finish
  | blocked

structure Value where
  tag : Bool
  inner : Option Bool := none
  deriving DecidableEq, Repr

structure State where
  regs : List (Nat × Value) := []
  searched : Bool := false
  reserved : Bool := false

def State.get (s : State) (i : Nat) : Option Value :=
  (s.regs.find? (fun entry => entry.1 == i)).map Prod.snd

def bit (b : Bool) : Value := ⟨b,none⟩

def payload (v : Value) : Option Value :=
  if v.tag then none else v.inner.map bit

def eval (x : Flags) (s : State) : Expr → Option Value
  | .insert => some (bit x.insert)
  | .remove => some (bit (!x.insert))
  | .hit => some (bit x.hit)
  | .bit b => some (bit b)
  | .load i => s.get i
  | .neg i => (s.get i).map fun v => bit (!v.tag)
  | .tag i => (s.get i).map fun v => bit v.tag
  | .one i => (s.get i).map fun v => bit (v.tag == true)
  | .wrap i => (s.get i).map fun v => ⟨false,some v.tag⟩
  | .payload i => (s.get i).bind payload
  | .whenOk e r => do
    let err ← s.get e
    if err.tag then return bit false else (s.get r).bind payload
  | .search | .grow => none

def write (x : Flags) (s : State) (i : Nat) (e : Expr) : Option State := do
  let (v, next) ← match e with
    | .search => do
      guard (!s.searched)
      pure (bit x.hit, {s with searched := true})
    | .grow => do
      guard (s.searched && !s.reserved)
      pure (bit (← x.ok), {s with reserved := true})
    | _ => pure (← eval x s e, s)
  return { next with regs := (i,v) :: s.regs }

abbrev Guards := List (Nat × Nat)

structure Output where
  error : Bool
  previous : Bool
  guards : Guards
  path : List Instr
  deriving DecidableEq, Repr

def record (site : Nat) (taken : Bool) (o : Output) :=
  {o with guards := (site, if taken then 1 else 0) :: o.guards}

-- No path number, expected reply, branch choices or local descriptor
-- observations are inputs to the interpreter.
def run (x : Flags) (s : State) : Tree → Option Output
  | .blocked => none
  | .finish => do
    guard (s.searched && s.reserved == x.ok.isSome)
    return ⟨(← s.get 2).tag, (← s.get 1).tag, [], []⟩
  | .put i e next => do
    let after ← write x s i e
    run x after next
  | .branch site e yes no => do
    let b := (← eval x s e).tag
    let out ← if b then run x s yes else run x s no
    return record site b out
  | .sample p next => do
    let out ← run x s next
    return {out with path := p :: out.path}

-- Check the short circuit before reading an inactive result member.
-- Reject reading an unbound value, even if a later write would hide it.
theorem shortCircuit :
    let s : State := {regs := [(2,bit true), (3,bit true)]}
    eval ⟨true,false,some false⟩ s (.whenOk 2 3) = some (bit false) ∧
    eval ⟨true,false,some false⟩ s (.payload 3) = none ∧
    eval ⟨true,false,some false⟩ s (.load 1) = none ∧
    eval ⟨true,true,none⟩ {regs := [(2,bit false)]} (.whenOk 2 3) = none := by
  decide +kernel

theorem consumption :
    let x : Flags := ⟨true,false,some false⟩
    write x {} 1 .grow = none ∧
    write x {searched := true} 2 .search = none ∧
    write x {searched := true, reserved := true} 3 .grow = none ∧
    run x {searched := true, regs := [(1,bit false),(2,bit false)]} .finish = none := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``shortCircuit
  checkNativeProofAxioms ``consumption

end NativeProof.LocalControl
