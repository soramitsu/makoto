import DataRankedSequentialFill
import DataRankedBooleanCases

/-! Check direct writes and intermediate arrays, literal and local
    limits, and all three arities. The writing declarations may
    depend on an earlier result in the same table. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Controls.Writes
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def vec := Ty.Array (.Int .U64) 4
def arr (k : SpecKind) : Spec := ⟨k,vec,sp⟩
def input := arr (.Local 0)

def row (name : String) (key : Nat) (target base more : Spec) : SpecFn :=
  let test := prop (.Binary .Eq (x key) target)
  let f := decl name (List.range (key+1)) (arr (.If test base more))
  {f with ret := vec,locals := f.locals.modify 0 (fun l => {l with ty := vec})}

def write (old : Spec) := arr (.SeqUpdate old (lit "0") (Finite.wide (.Int "7")))

def pair (i : Nat) (d : String) (base : Spec) :=
  row "pair" 1 (lit "0") base (write (arr (.Call i [input,sub 1 d])))

def triple (target : Spec) (j : Nat) :=
  row "triple" 2 target (arr (.Call 0 [input,x 1]))
    (write (arr (.Call 1 [input,x j,sub 2 "1"])))

def through (id : Nat) (prev : Spec) (shadow : Nat) :=
  let a : Binder := ⟨3,"a",vec,none⟩
  let b : Binder := ⟨shadow,"b",vec,none⟩
  let call := arr (.Call 2 [input,x 1,x 2,sub 3 "1"])
  row "through" 3 (lit "16") input
    (arr (.Let a call (arr (.Let b (write prev) (write (arr (.Bound id)))))))

def table : Program :=
  ⟨"writing",["main"],[],[],[pair 0 "1" input,triple (x 1) 1,
    through 4 (arr (.Bound 3)) 4],[],[],[],none⟩

def noneSelected := fun _ : Nat => false

theorem complete : Supply.complete (Sequential.check 3 noneSelected noneSelected) table plan = true :=
  by cbv

theorem equations : ∃ M, Follows table M := Sequential.modeled complete

theorem refused :
    Countdown.read 0 (pair 1 "1" input) = false ∧
    Countdown.read 0 (pair 0 "0" input) = false ∧
    Countdown.read 0 (pair 0 "1" (arr (.Call 1 []))) = false ∧
    Countdown.read 1 (triple (x 2) 1) = false ∧
    Countdown.read 1 (triple (x 1) 2) = false ∧
    Countdown.read 2 (through 5 (arr (.Bound 3)) 4) = false ∧
    Countdown.read 2 (through 4 input 4) = false ∧
    Countdown.read 2 (through 3 input 3) = false ∧
    Sequential.ready Sequential.accepts table noneSelected 4 = false := by cbv

#print axioms complete
#print axioms equations
#print axioms refused
end Makoto.S1.Raw.Full.Goal.Ranked.Controls.Writes
