import RuntimeWidth

/-! Local semantics of the two complete ExceptionClass functions. The
AArch64 case starts with the result of the call to UsingAArch32. -/

namespace NiuePay.TopControl.Live
set_option autoImplicit false

inductive Origin where
  | either | a32 | a64

def Origin.accepts (origin : Origin) (from32 : Bool) : Bool :=
  match origin with
  | .either => true
  | .a32 => from32
  | .a64 => !from32

structure Rule where
  tag : Nat
  ec : Int
  valid : Bool
  origin : Origin

structure Classifier where
  rules : List Rule
  adjustments : List Expr

structure Context where
  enc : Nat
  from32 : Bool
  currentEL : Nat
  targetEL : Nat

inductive ClassResult where
  | unreachable
  | originAssertion
  | lengthAssertion
  | ok (ec il : Int)

def adjusted (s : Context) (ec : Int) (expr : Expr) : Int :=
  arithmetic {x := ec, from32 := s.from32, currentEL := s.currentEL, targetEL := s.targetEL} expr

def classify (p : Classifier) (il : Context → Bool → Option Int)
    (s : Context) (tag : Nat) : ClassResult :=
  match p.rules.find? (fun r => r.tag == tag) with
  | none => .unreachable
  | some r =>
    if r.origin.accepts s.from32 then
      let ec := p.adjustments.foldl (adjusted s) r.ec
      match il s r.valid with
      | some bit => .ok ec bit
      | none => .lengthAssertion
    else .originAssertion

def cClass32 (e : Code) (p : Classifier) :=
  classify p (fun s v => some (exception32 e s.enc v))

def cClass64 (e : Code) (p : Classifier) :=
  classify p (fun s v => exception64 e s.enc v s.from32)

def sailClass32 (p : Classifier) :=
  classify p (fun s v => some (sailIL s.enc v))

def sailClass64 (p : Classifier) :=
  classify p (fun s v => sailIL64 s.enc v s.from32)

end NiuePay.TopControl.Live
