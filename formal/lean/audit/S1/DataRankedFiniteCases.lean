import DataRankedFinitePackage
import DataRankedCases

/-! A complete two-row interpretation and rejected changes to
    recursive calls, binders, result bounds and reserved rows. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Controls.Finite
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def wide (k : SpecKind) : Spec := ⟨k,.Int .U64,sp⟩
def small (k : SpecKind) : Spec := ⟨k,.Int .U16,sp⟩
def stop (key : Nat) := prop (.Binary .Eq (x key) (lit "0"))

def frame (i id : Nat) (tail : Spec) : SpecFn :=
  let last : Binder := ⟨0,"last",.MathInt,none⟩
  let before := wide (.Call i [wide (.Local 0),x 1,⟨.Bound id,.MathInt,sp⟩])
  let combine := wide (.Machine .BitOr .U64 [before,tail])
  let more := wide (.Let last (sub 2 "1") combine)
  let f := decl "word" [0,1,2] (wide (.If (stop 2) (wide (.Int "0")) more))
  {f with ret := .Int .U64,locals := f.locals.modify 0 (fun l => {l with ty := .Int .U64})}

def bits (i id : Nat) (shift : MachineOp) (test : Spec) : SpecFn :=
  let prev : Binder := ⟨0,"prev",.Int .U16,none⟩
  let after : Binder := ⟨1,"after",.Int .U16,none⟩
  let before := small (.Call i [small (.Local 0),sub 1 "1"])
  let move := small (.Machine shift .U16 [small (.Bound 0),⟨.Int "1",.Int .U32,sp⟩])
  let mask := small (.Machine .BitXor .U16 [small (.Bound 1),small (.Int "3")])
  let choose := small (.If test mask (small (.Bound id)))
  let more := small (.Let prev before (small (.Let after move choose)))
  let f := decl "bits" [0,1] (small (.If (stop 1) (small (.Local 0)) more))
  {f with ret := .Int .U16,locals := f.locals.modify 0 (fun l => {l with ty := .Int .U16})}

def pair : Program :=
  ⟨"finite",["main"],[],[],[frame 0 0 (wide (.Local 0)),
    bits 1 1 .ShlWrap (prop (.Bool true))],[],[],[],none⟩

theorem accepted : FiniteChain.complete pair plan = true := by cbv

theorem modeled : ∃ M, Follows pair M := FiniteChain.modeled accepted

theorem refused :
    FiniteChain.accepts 0 (frame 1 0 (wide (.Local 0))) = false ∧
    FiniteChain.accepts 0 (frame 0 1 (wide (.Local 0))) = false ∧
    FiniteChain.accepts 0 (frame 0 0 (wide (.Call 1 []))) = false ∧
    FiniteChain.accepts 1 (bits 0 1 .ShlWrap (prop (.Bool true))) = false ∧
    FiniteChain.accepts 1 (bits 1 0 .ShlWrap (prop (.Bool true))) = false ∧
    FiniteChain.accepts 1 (bits 1 1 .Shl (prop (.Bool true))) = false ∧
    FiniteChain.accepts 1 (bits 1 1 .ShlWrap (prop (.Call 0 []))) = false ∧
    FiniteChain.check pair (fun _ => true) plan = false := by cbv

#print axioms accepted
#print axioms modeled
#print axioms refused
end Makoto.S1.Raw.Full.Goal.Ranked.Controls.Finite
