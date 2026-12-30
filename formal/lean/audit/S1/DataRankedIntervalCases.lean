import DataRankedIntervalAgreement
import DataRankedIntervalFill
import DataRankedFiniteCases

/-! Verify both arities and both helper layers in one table. A
    changed recursive argument or an unbounded helper fails the
    structural check before any choice of trajectory. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Controls.Endpoints
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def output (name : String) (types : List Ty) (body : Spec) : SpecFn :=
  let f := decl name (List.range types.length) body
  let ls := (f.locals.zip types).map fun (l,t) => {l with ty := t}
  {f with ret := .Int .U64,locals := ls}

def leaf (op : MachineOp) : SpecFn :=
  output "leaf" [.Int .U64] (Finite.wide (.Machine op .U64 [Finite.wide (.Local 0),Finite.wide (.Int "1")]))

def helper (i : Nat) : SpecFn :=
  output "helper" [.Int .U64,.Int .U64]
    (Finite.wide (.Machine .BitNot .U64 [Finite.wide (.Call i [Finite.wide (.Local 0)])]))

def short (i k : Nat) (d : String) (data : Spec) : SpecFn :=
  let test := prop (.Binary .Eq (x 2) (x 1))
  let before := Finite.wide (.Call i [Finite.wide (.Local 0),x 1,sub 2 d])
  output "short" [.Int .U64,.MathInt,.MathInt]
    (Finite.wide (.If test (Finite.wide (.Int "0")) (Finite.wide (.Call k [before,data]))))

def long (i k : Nat) (j : Nat) : SpecFn :=
  let test := prop (.Binary .Eq (x 3) (x 2))
  let before := Finite.wide (.Call i [Finite.wide (.Local 0),Finite.wide (.Local j),x 2,sub 3 "1"])
  output "long" [.Int .U64,.Int .U64,.MathInt,.MathInt]
    (Finite.wide (.If test (Finite.wide (.Local 0)) (Finite.wide (.Call k [before,Finite.wide (.Local 1)]))))

def exampleTable : Program :=
  ⟨"interval",["main"],[],[],[leaf .BitXor,helper 0,short 2 1 "1" (Finite.wide (.Local 0)),
    long 3 1 1],[],[],[],none⟩

theorem complete : Interval.complete exampleTable plan = true := by cbv

theorem equations : ∃ M, Follows exampleTable M := Interval.modeled complete

theorem refused :
    (Interval.read exampleTable 2 (short 3 1 "1" (Finite.wide (.Local 0)))).isNone = true ∧
    (Interval.read exampleTable 2 (short 2 0 "1" (Finite.wide (.Local 0)))).isNone = true ∧
    (Interval.read exampleTable 2 (short 2 1 "0" (Finite.wide (.Local 0)))).isNone = true ∧
    (Interval.read exampleTable 2 (short 2 1 "1" (Finite.wide (.Call 2 [])))).isNone = true ∧
    (Interval.read exampleTable 3 (long 3 1 0)).isNone = true ∧
    Helpers.parent {exampleTable with specFns := [leaf .Shl,helper 0]} 1 = false ∧
    Helpers.parent {exampleTable with specFns := [leaf .BitXor,helper 1]} 1 = false ∧
    Interval.check exampleTable (fun _ => true) plan = false := by cbv

#print axioms complete
#print axioms equations
#print axioms refused
end Makoto.S1.Raw.Full.Goal.Ranked.Controls.Endpoints
