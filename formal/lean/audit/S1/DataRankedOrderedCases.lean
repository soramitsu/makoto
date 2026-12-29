import DataRankedOrderedPackage
import DataRankedSequentialCases

/-! One helper, a vector iteration and both record layouts.
    These synthetic checks concern only the interpretation of raw
    declarations and place no assumptions on executable inputs. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Controls.Ordered
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def vec := Ty.Array (.Int .U64) 1
def arr (k : SpecKind) : Spec := ⟨k,vec,sp⟩
def obj (k : SpecKind) : Spec := ⟨k,.Struct 0,sp⟩
def int := Finite.wide (.Int "1")
def sum (op : MachineOp) := Finite.wide (.Machine op .U64 [int,int])

def helper (op : MachineOp) : SpecFn :=
  let body := arr (.Array [sum op])
  let f := decl "helper" [0,1] body
  {f with ret := vec,locals := f.locals.map (fun d => {d with ty := vec})}

def row (name : String) (i : Nat) (kind : SpecKind → Spec) (t : Ty) (tail : Spec) : SpecFn :=
  let old : Binder := ⟨3,"old",t,none⟩
  let call := kind (.Call i [kind (.Local 0),x 1,sub 2 "1"])
  let body := kind (.If (Finite.stop 2) (kind (.Local 0)) (kind (.Let old call tail)))
  let f := decl name [0,1,2] body
  {f with ret := t,locals := f.locals.modify 0 (fun d => {d with ty := t})}

def moved (j : Nat) : Spec :=
  let item : Binder := ⟨4,"item",.Int .U64,none⟩
  let view : Spec := ⟨.View (arr (.Bound j)),.Seq (.Int .U64),sp⟩
  let take := Finite.wide (.SeqIndex view (lit "0"))
  arr (.Let item take (arr (.Array [Finite.wide (.Bound 4)])))

def record (large : Bool) (pos j block source : Nat) : Spec :=
  let extra : Binder := ⟨4,"index",.MathInt,none⟩
  let buf : Binder := ⟨5,"scratch",vec,none⟩
  let state : Binder := ⟨6,"state",vec,none⟩
  let field := fun i => arr (.Field (obj (.Bound 3)) i)
  let write := arr (.SeqUpdate (field (pos+1)) (lit "0") int)
  let yes := arr (.Call j [field pos,arr (.Bound 5)])
  let pick := arr (.If (Finite.stop 1) yes (field pos))
  let orig := fun i => xfield i
  let words := arr (.Bound 6)
  let scratch := arr (.Bound block)
  let fields := if large then [orig 0,words,scratch,orig 3,orig source]
    else [words,scratch,orig source]
  let body := obj (.Struct 0 fields)
  obj (.Let extra (lit "0") (obj (.Let buf write (obj (.Let state pick body)))))
where
  xfield (i : Nat) : Spec := ⟨.Field (obj (.Local 0)) i,.MathInt,sp⟩

def table (op : MachineOp) : Program :=
  ⟨"ordered",["main"],[],[],[helper op,row "move" 1 arr vec (moved 3),
    row "small" 2 obj (.Struct 0) (record false 0 0 5 2),
    row "large" 3 obj (.Struct 0) (record true 1 0 5 4)],[],[],[],none⟩

def exampleTable := table .AddWrap
def noRows := fun _ : Nat => false

theorem complete : Ranked.Ordered.check 1 4 noRows noRows exampleTable plan = true := by cbv

theorem equations : ∃ M, Follows exampleTable M := Ranked.Ordered.modeled complete

theorem refused :
    Vectors.result 1 (Vectors.previous 3) (moved 4) = false ∧
    Vectors.result 2 (Vectors.previous 3) (moved 3) = false ∧
    Iteration.check 1 exampleTable 2 (row "move" 1 arr vec (moved 3)) = false ∧
    Records.accepts exampleTable 1 2 false 3 (record false 1 0 5 2) = false ∧
    Records.accepts exampleTable 1 2 false 3 (record false 0 2 5 2) = false ∧
    Records.accepts exampleTable 1 2 false 3 (record false 0 0 6 2) = false ∧
    Records.accepts exampleTable 1 3 true 3 (record true 1 0 5 3) = false ∧
    Records.accepts (table .Shl) 1 3 true 3 (record true 1 0 5 4) = false ∧
    Ranked.Ordered.checked (Records.accepted 1) exampleTable 5 = false := by cbv

#print axioms complete
#print axioms equations
#print axioms refused
end Makoto.S1.Raw.Full.Goal.Ranked.Controls.Ordered
