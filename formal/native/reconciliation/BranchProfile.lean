import BranchInterpreter

/-! Executable paths through BRBEBranch, SPEBranch and SPEBranch__1.
A filter call, entry to an enabled recording block, or an unsupported
statement stops this projection. Each observation is kept in order.
Kinds stand for ordinary branch tags, excluding exception and ERET.
Target, condition and EL are symbolic inputs. -/
namespace NiuePay.BranchProfile
open BranchHelper
open BranchInterpreter (Frame)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

inductive Value where
  | unit | unset | unknown | bit (b : Bool)
  | ordinary | eret | exception | target | condition | el
  | pms | one | fixed (b : Bool) | bits (b : Bool) | ref (i : Nat)
  deriving DecidableEq

inductive Event where
  | allowed (b : Bool)
  | last (b : Bool)
  | forward (taken : Bool)
  | pbt (b : Bool)
  | enabled (b : Bool)
  | previous (b : Bool)
  deriving DecidableEq

abbrev Log := List Event

inductive Op where
  | eq | ne | neg | allowed | filter | next | enabled | pbt | isZero | recreate | convert

inductive Expr where
  | lit (v : Value)
  | get (i : Nat)
  | both (a b : Expr)
  | either (a b : Expr)
  | op (f : Op) (args : List Expr)

inductive Dest where
  | slot (i : Nat) | last | previous | discard

inductive Instr where
  | decl (i : Nat)
  | put (d : Dest) (x : Expr)
  | test (x : Expr) (skip : Nat)
  | jump (skip : Nat)
  | done (x : Expr)
  | stop

abbrev Code := List Instr

structure Paths where
  record : Code
  wrapper : Code
  sample : Code

abbrev Env := List (Nat × Value)

structure Memory where
  env : Env
  allow : Bool
  pbt : Bool
  enabled : List Bool
  events : Log

abbrev Step := StateT Memory Option

def emit (e : Event) : Step Unit :=
  modify fun s => { s with events := e :: s.events }

def put (i : Nat) (v : Value) : Step Unit :=
  modify fun s => { s with env := (i,v) :: s.env }

def read (i : Nat) : Step Value := do
  let s ← get
  let some v := s.env.lookup i | failure
  return v

def primitive : Op → List Value → Step Value
  | .eq, [a,b] => return .bit (decide (a = b))
  | .ne, [a,b] => return .bit (decide (a ≠ b))
  | .neg, [.bit b] => return .bit (!b)
  | .allowed, [.el] => do
    let b := (← get).allow
    emit (.allowed b)
    return .bit b
  | .next, [.target,.ordinary,.condition,.bit t,.bit false] => do
    emit (.forward t)
    return .unit
  | .enabled, [] | .enabled, [.unit] => do
    let b :: tail := (← get).enabled | failure
    modify fun s => { s with enabled := tail }
    emit (.enabled b)
    return .bit b
  | .pbt, [.pms] => do
    let b := (← get).pbt
    emit (.pbt b)
    return .fixed b
  | .isZero, [.fixed b] | .isZero, [.bits b] => return .bit (!b)
  | .recreate, [.ref i] => do
    put i .unset
    return .unit
  | .convert, [.ref i,.fixed b,.one,.bit true] => do
    let .unset ← read i | failure
    put i (.bits b)
    return .unit
  | _, _ => failure

/-- Boolean connectives in the Sail guard are short-circuiting. In C
the corresponding decisions use tests and forward jumps. -/
def eval : Nat → Expr → Step Value
  | 0, _ => failure
  | _+1, .lit v => return v
  | _+1, .get i => read i
  | n+1, .both a b => do
    let .bit x ← eval n a | failure
    if x then eval n b else return .bit false
  | n+1, .either a b => do
    let .bit x ← eval n a | failure
    if x then return .bit true else eval n b
  | n+1, .op f args => do
    primitive f (← args.mapM (eval n))

def store : Dest → Value → Step Unit
  | .slot i,v => put i v
  | .last,.bit b => emit (.last b)
  | .previous,.bit b => emit (.previous b)
  | .discard,.unit => pure ()
  | _,_ => failure

def run : Nat → Code → Step Log
  | 0, _ | _, [] | _, .stop::_ => failure
  | n+1, .decl i :: rest => do
    put i .unset
    run n rest
  | n+1, .put d x :: rest => do
    store d (← eval 16 x)
    run n rest
  | n+1, .test x k :: rest => do
    let .bit b ← eval 16 x | failure
    run n (if b then rest else rest.drop k)
  | n+1, .jump k :: rest => run n (rest.drop k)
  | _+1, .done x :: _ => do
    let .unit ← eval 16 x | failure
    let s ← get
    guard s.enabled.isEmpty
    return s.events.reverse

def execute (code : Code) (env : Env) (a p : Bool) (es : List Bool) : Option Log :=
  ((run code.length code).run ⟨env,a,p,es,[]⟩).map Prod.fst

def record (p : Paths) (allow : Bool) :=
  execute p.record [(0,.ordinary),(1,.condition),(2,.target)] allow false []

def wrapper (p : Paths) (taken : Bool) :=
  execute p.wrapper [(0,.target),(1,.ordinary),(2,.condition),(3,.bit taken)] false false []

/-- The first query is reached only for a taken branch with PBT set.
Answer it independently of the second query, even on the same EL. -/
def sample (p : Paths) (taken pbt first second : Bool) :=
  execute p.sample [(0,.target),(1,.ordinary),(2,.condition),(3,.bit taken),(4,.bit false)]
    false pbt (if taken && pbt then [first,second] else [second])

def history (taken pbt : Bool) : Log :=
  (if taken then [.pbt pbt] else []) ++
  (if taken && pbt then [.enabled false] else []) ++
  [.enabled false] ++ (if taken then [.previous false] else [])

def Inactive (taken pbt first second : Bool) : Prop :=
  second = false ∧ (taken && pbt = true → first = false)

instance (t b x y : Bool) : Decidable (Inactive t b x y) := by
  unfold Inactive
  infer_instance

def Checked (p : Paths) : Prop :=
  (∀ a, record p a = if a then none else some [.allowed false,.last false]) ∧
  (∀ t, wrapper p t = some [.forward t]) ∧
  ∀ t b x y, sample p t b x y = if Inactive t b x y then some (history t b) else none

instance (p : Paths) : Decidable (Checked p) := by
  unfold Checked
  infer_instance

variable {p q : Paths}

theorem permitted (ok : Checked p) (a : Bool) :
    (record p a).isSome = true ↔ a = false := by
  rw [ok.1]
  cases a <;> decide

theorem guards (ok : Checked p) (t b x y : Bool) :
    (sample p t b x y).isSome = true ↔ Inactive t b x y := by
  rw [ok.2.2]
  split <;> simp_all

def through (p : Paths) (taken pbt first second : Bool) : Option Log := do
  let [Event.forward t] ← wrapper p taken | none
  let es ← sample p t pbt first second
  return .forward t :: es

theorem effects (ok : Checked p) (t b x y : Bool) (off : Inactive t b x y) :
    through p t b x y = some (.forward t :: history t b) := by
  simp [through,ok.2.1,ok.2.2,off]

theorem correspondence (left : Checked p) (right : Checked q) (a t b x y : Bool) :
    record p a = record q a ∧ wrapper p t = wrapper q t ∧
    sample p t b x y = sample q t b x y ∧ through p t b x y = through q t b x y := by
  simp [through,left.1,right.1,left.2.1,right.2.1,left.2.2,right.2.2]

def commit (f : Frame) : Event → Frame
  | .last b => {f with state := {f.state with lastValid := b}}
  | .previous b => {f with state := {f.state with previousValid := b}}
  | _ => f

/-- Replace the two effect summaries with execution of the projected
helper code. The branch interpreter supplies ordinary branch tags. -/
def action (p : Paths) (b : Bool) (m : Model) (cfg : Config) (r : Request) (f : Frame) :
    BranchProgram.Action → Option Frame
  | .record _ => (record p false).map fun es => es.foldl commit f
  | .sample _ t => (through p t b false false).map fun es => es.foldl commit f
  | a => BranchInterpreter.applyAction m cfg r f a

theorem action_eq (ok : Checked p) (b : Bool) (m : Model) (cfg : Config) (r : Request) :
    action p b m cfg r = BranchInterpreter.applyAction m cfg r := by
  funext f a
  cases a <;> try rfl
  · rw [action,ok.1]
    rfl
  · rename_i k t
    rw [action,effects ok t b false false (by simp [Inactive])]
    cases t <;> cases b <;> rfl

open BranchProgram BranchInterpreter in
def interpret (p : Paths) (b : Bool) (pr : Programs) (m : Model) (cfg : Config)
    (s : State) (r : Request) : Option Result := do
  let trace ← BranchProgram.execute pr (code r)
  let init := {s with kind := enter m s.kind, taken := false}
  let f ← trace.foldlM (action p b m cfg r) ⟨init,none,none⟩
  let next := if f.state.taken then f.state else {f.state with pc := (f.state.pc+4)%2^64}
  return ⟨next,f.output⟩

theorem agree (ok : Checked p) {pr : BranchProgram.Programs} (full : BranchProgram.covers pr = true)
    {m : Model} (valid : Valid m) (cfg : Config) (s : State) (r : Request)
    (known : BranchInterpreter.code r ≠ some 134) (b : Bool) :
    interpret p b pr m cfg s r = step m cfg s r := by
  rw [← BranchInterpreter.agree full valid cfg s r known]
  unfold interpret BranchInterpreter.interpret
  rw [action_eq ok]

#print axioms permitted
#print axioms guards
#print axioms effects
#print axioms correspondence
#print axioms action_eq
#print axioms agree
end NiuePay.BranchProfile
