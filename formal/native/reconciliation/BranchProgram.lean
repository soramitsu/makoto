import BranchWrites

/-! Interpret the flattened BranchTo and BranchNotTaken statements.
The target and the address helper's result are separate symbolic values.
The condition flag and EL are also opaque. A primitive accepts only the
argument shapes with the indicated meaning, including bit widths and
source/target order. The interpreter never follows an unimplemented path.

This covers AArch64 with BRBE and SPE present. The fall-through UNKNOWN
bits argument is instantiated with zero, as in this C configuration.
The reader supplies fresh scratch names, typed locals and forward edges. -/
namespace NiuePay.BranchProgram
open BranchHelper
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

inductive Value where
  | bit (b : Bool) | number (n : Nat) | kind (tag : Nat)
  | unset | unit | text | raw | mapped | condition | el | zero64
  | ref (slot : Nat)
  deriving DecidableEq

inductive Action where
  | hint (k : Nat) | mapTarget | record (k : Nat) | sample (k : Nat) (taken : Bool)
  | announce | setPC | setTaken
  deriving DecidableEq

inductive Op where
  | same | neg | both | either | assertion | a32 | brbe | spe | bits | subrange
  | integer | reset | convert | narrow | wide | extend | length | project
  | hint | address | record | sample | announce

inductive Term where
  | lit (v : Value)
  | read (i : Nat)
  | apply (op : Op) (args : List Term)

inductive Dest where
  | temp (i : Nat) | discard | pc | taken

inductive Instr where
  | put (whereTo : Dest) (e : Term)
  | decl (i : Nat)
  | test (e : Term) (skip : Nat)
  | jump (skip : Nat)
  | done (e : Term)

abbrev Env := List (Nat × Value)
abbrev Code := List Instr

inductive Response where
  | pureVal (v : Value)
  | emit (a : Action) (v : Value)
  | write (i : Nat) (v : Value)

open Value Response in
def prim : Op → List Value → Option Response
  | .same, [.number a,.number b] | .same, [.kind a,.kind b] =>
    some (.pureVal (.bit (a == b)))
  | .neg, [.bit b] => some (.pureVal (.bit (!b)))
  | .both, [.bit a,.bit b] => some (.pureVal (.bit (a && b)))
  | .either, [.bit a,.bit b] => some (.pureVal (.bit (a || b)))
  | .assertion, [.bit true] | .assertion, [.bit true,.text] => some (.pureVal .unit)
  | .a32, [] | .a32, [.unit] => some (.pureVal (.bit false))
  | .brbe, [] | .brbe, [.unit] | .spe, [] | .spe, [.unit] => some (.pureVal (.bit true))
  | .bits, [.number 64] => some (.pureVal .zero64)
  | .integer, [.number n] => some (.pureVal (.number n))
  | .subrange, [.raw,.number 63,.number 0] => some (.pureVal .raw)
  | .reset, [.ref i] => some (.write i .unset)
  | .length, [.ref i,.raw] => some (.write i (.number 64))
  | .convert, [.ref i,.number n] => some (.write i (.number n))
  | .project, [.ref i,.raw,.number 63,.number 0] => some (.write i .raw)
  | .wide, [.ref i,.number 0,.number 64,.bit true] => some (.write i .zero64)
  | .narrow, [.raw,.bit true] => some (.pureVal .raw)
  | .narrow, [.mapped,.number 64,.bit true] => some (.pureVal .mapped)
  | .hint, [.kind k] => some (.emit (.hint k) .unit)
  | .address, [.raw,.el] => some (.emit .mapTarget .mapped)
  | .record, [.kind k,.condition,.mapped] => some (.emit (.record k) .unit)
  | .sample, [.raw,.kind k,.condition,.bit true] => some (.emit (.sample k true) .unit)
  | .sample, [.zero64,.kind k,.condition,.bit false] => some (.emit (.sample k false) .unit)
  | .announce, [.number 64,.mapped] => some (.emit .announce .unit)
  | _, _ => none

def pureValue : Response → Option Value
  | .pureVal v => some v
  | _ => none

/-- Only a root call may have a side effect. In particular both operands
of a Boolean operator must be pure and defined before we accept it. -/
def expression (env : Env) : Nat → Term → Option Response
  | 0, _ => none
  | _+1, .lit v => some (.pureVal v)
  | _+1, .read i => (env.lookup i).map .pureVal
  | n+1, .apply op args => do
    let vs ← args.mapM fun e => (expression env n e).bind pureValue
    prim op vs

abbrev Trace := List Action

def store (d : Dest) (env : Env) (es : Trace) (v : Value) : Option (Env × Trace) :=
  match d,v with
  | .temp i,_ => some ((i,v)::env,es)
  | .discard,.unit => some (env,es)
  | .pc,.mapped => some (env,.setPC::es)
  | .taken,.bit true => some (env,.setTaken::es)
  | _,_ => none

def update (d : Dest) (env : Env) (es : Trace) : Response → Option (Env × Trace)
  | .pureVal v => store d env es v
  | .emit a v => store d env (a::es) v
  | .write i v => store d ((i,v)::env) es .unit

def run : Nat → Code → Env → Trace → Option Trace
  | 0, _, _, _ | _, [], _, _ => none
  | n+1, st::rest, env, es => do
    match st with
    | .decl i => run n rest ((i,.unset)::env) es
    | .put d e =>
      let v ← expression env 16 e
      let (env',es') ← update d env es v
      run n rest env' es'
    | .test e skip =>
      let .pureVal (.bit b) ← expression env 16 e | none
      run n (if b then rest else rest.drop skip) env es
    | .jump skip => run n (rest.drop skip) env es
    | .done e =>
      let .pureVal .unit ← expression env 16 e | none
      return es.reverse

structure Programs where
  taken : Code
  fall : Code

def execute (p : Programs) (k : Option Nat) : Option Trace :=
  let code := if k.isSome then p.taken else p.fall
  let inputs := [(0,Value.kind (k.getD 128)), (1,.condition), (2,.raw)]
  run code.length code inputs []

def expected : Option Nat → Trace
  | none => [.sample 128 false]
  | some k => [.hint k,.mapTarget] ++ (if k == 133 then [] else [.record k]) ++
               [.sample k true,.announce,.setPC,.setTaken]

def covers (p : Programs) : Bool :=
  [none,some 128,some 129,some 130,some 131,some 132,some 133].all fun k =>
    decide (execute p k = some (expected k))

theorem accepted {p : Programs} (ok : covers p = true) (k : Option Nat)
    (known : k ∈ [none,some 128,some 129,some 130,some 131,some 132,some 133]) :
    execute p k = some (expected k) :=
  of_decide_eq_true (List.all_eq_true.mp ok k known)

#print axioms accepted
end NiuePay.BranchProgram
