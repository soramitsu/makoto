import AddressInstances
/-! Read the emulator outcome and its wrapper. Both entry points are unit
functions. Any other instruction, argument or early exit is unsupported.
Notification events are observable in the address-wrapper trace. Their
implementations can be removed from a subsequent machine-state replay. -/
namespace NiuePay.EmulatorCallbacks
open AddressFlow AddressInstances
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

inductive Port where
  | beginTranslation | endTranslation
  deriving DecidableEq

def name : Port → String
  | .beginTranslation => "start"
  | .endTranslation => "end"

def argument : Port → String
  | .beginTranslation => "tsi"
  | .endTranslation => "desc"

def domain : Port → String
  | .beginTranslation => "TranslationStartInfo"
  | .endTranslation => "AddressDescriptor"

abbrev Tokens := List String

def sourceBody (p : Port) : Tokens :=
  let variableName := "'trans_" ++ name p
  let fn := "sail_translation_" ++ name p
  ["outcome",fn,":",variableName,"->","unit","with",variableName,":","Type","=",
   "{","impl","emulator","(","_",")","=","(",")","}"]

def sourceWrapper (p : Port) : Tokens :=
  let fn := "sail_translation_" ++ name p
  ["instantiation",fn,"with","'trans_" ++ name p,"=",domain p,
   "function",name p ++ "_translation","(",argument p,")","=",fn,"(",argument p,")"]

structure Locals where
  result : Nat
  finish : Nat
  escape : Nat

structure Observed where
  arg : Nat
  stub : Locals
  caller : Locals
  sail : Tokens
  entry : Tokens
  generated : Tokens
  wrapper : Tokens

def routine (p : Port) (fn arg : String) (n : Locals) (rhs : Tokens) : Tokens :=
  let res := "zcbz3" ++ toString n.result
  let done := "end_function_" ++ toString n.finish
  let escape := "end_block_exception_" ++ toString n.escape
  ["unit",fn,"(","struct","z" ++ domain p,arg,")","{",
   "__label__",done,",",escape,";","unit",res,";",res,"="] ++ rhs ++
  [";",done,":",";","return",res,";",escape,":",";","return","UNIT",";","}"]

def stubName (p : Port) := "zsail_translation_" ++ name p

def sourceAccepts (p : Port) (o : Observed) : Bool :=
  decide (o.sail = sourceBody p) && decide (o.entry = sourceWrapper p)

def generatedAccepts (p : Port) (o : Observed) : Bool :=
  let a := "z" ++ argument p
  decide (o.generated = routine p (stubName p) ("zgsz3" ++ toString o.arg) o.stub ["UNIT"]) &&
    decide (o.wrapper = routine p ("z" ++ name p ++ "_translation") a o.caller
      [stubName p,"(",a,")"])

structure Callbacks where
  first : Observed
  last : Observed
  targets : Tokens

def targets : Tokens := ["$target_set","emulator","c","ocaml","interpreter","systemverilog"]

def accept (xs : Callbacks) (side : Bool) : Bool :=
  let read := if side then generatedAccepts else sourceAccepts
  decide (xs.targets = targets) && read .beginTranslation xs.first && read .endTranslation xs.last

variable {α : Type} {xs : Callbacks}

/-- A supported leaf returns unit immediately. The wrapper only passes
its argument to that leaf. Calls to all other operations remain external. -/
def invoke (xs : Callbacks) (side : Bool) (f : α → Event → Option α)
    (x : α) (e : Event) : Option α :=
  match e with
  | .start | .finish => if accept xs side then some x else none
  | _ => f x e

theorem normal {side : Bool} (h : accept xs side = true)
    (f : α → Event → Option α) (x : α) :
    invoke xs side f x .start = some x ∧ invoke xs side f x .finish = some x := by
  simp [invoke,h]

theorem matched (src : accept xs false = true) (tgt : accept xs true = true)
    (f : α → Event → Option α) (x : α) (q : Query) :
    play (invoke xs false f) x current q = play (invoke xs true f) x output q := by
  have eq : invoke xs false f = invoke xs true f := by
    funext s e
    cases e <;> simp [invoke,src,tgt]
  rw [eq]
  exact (AddressInstances.matched _ _ _).2

theorem historic (tgt : accept xs true = true)
    (f : α → Event → Option α)
    (reg : ∀ x, f x .regime = some x) (info : ∀ x, f x .info = some x)
    (x : α) (q : Query) :
    play (invoke xs true f) x output q = play f x snapshot q := by
  have before : ∀ es : Trace, ∀ a, es.foldlM (invoke xs true f) a = (reduce es).foldlM f a := by
    intro es a
    induction es generalizing a with
    | nil => rfl
    | cons e es ih =>
      cases e <;> simp [reduce,added,invoke,tgt,reg,info,List.foldlM_cons] <;>
        first | exact ih a | exact congrArg (fun k => (f a _).bind k) (funext (ih ·))
  simp only [play,complete outputOk,complete snapshotOk,Option.bind_eq_bind,Option.bind_some]
  rw [before,erase]

#print axioms normal
#print axioms matched
#print axioms historic
end NiuePay.EmulatorCallbacks
