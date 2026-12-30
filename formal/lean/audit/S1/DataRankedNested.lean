import DataRankedCases

/-! Exercise recursive calls in arguments, scoped expressions,
    machine operations, match arms and binder ranges. These are
    controls for the interpretation check on specification syntax. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Controls
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def order : Plan := ⟨id,fun _ => 0⟩

def nested (step : Spec) : Program :=
  let helper := decl "helper" [0] (prop (.Local 0))
  let boolean := {helper with recursive := false,locals := helper.locals.map fun d => {d with ty := .Bool}}
  let body := prop (.If (prop (.Binary .Gt (x 0) (lit "0"))) step (prop (.Bool false)))
  ⟨"nested",["main"],[],[],[boolean,decl "test" [0] body],[],[],[],none⟩

def call (d : String) := prop (.Call 1 [sub 0 d])
def through (a : Spec) := prop (.Call 0 [prop (.Old a)])
def flags (a : Spec) : Spec :=
  let bs : Spec := ⟨.SeqLit [a],.Seq .Bool,sp⟩
  let n : Spec := ⟨.SeqLen bs,.MathInt,sp⟩
  let byte : Spec := ⟨.Machine .Cast .U8 [n],.Int .U8,sp⟩
  ⟨.Lift ⟨.Machine .AddWrap .U8 [byte,byte],.Int .U8,sp⟩,.MathInt,sp⟩

def bindings (d t b : Spec) : Spec :=
  let range : Binder := ⟨0,"i",.MathInt,some (lit "0",flags t)⟩
  let test := prop (.Forall [range] (prop (.Exists [⟨1,"v",.Bool,none⟩] b)))
  let arms : List SpecArm := [⟨.Bool true,test⟩,⟨.Bool false,through d⟩]
  prop (.Let ⟨2,"binding",.Bool,none⟩ (through d) (prop (.Match (prop (.Bound 2)) arms)))

theorem nestedOK : recognized (nested (bindings (call "1") (call "1") (call "1"))) order = true := by
  cbv

theorem nestedRefused :
    recognized (nested (bindings (call "0") (call "1") (call "1"))) order = false ∧
    recognized (nested (bindings (call "1") (call "0") (call "1"))) order = false ∧
    recognized (nested (bindings (call "1") (call "1") (call "0"))) order = false ∧
    recognized (nested (bindings (call "1") (call "1") (prop .Result))) order = false := by
  cbv

#print axioms nestedOK
#print axioms nestedRefused
end Makoto.S1.Raw.Full.Goal.Ranked.Controls
