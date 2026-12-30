import DataErasedCompoundInfer
import DataErasedQuantifiedCases

/-! A total loop, a direct caller and a lemma on two Boolean values
    and one option. The executable guard establishes the lemma's
    precondition. The second and third arguments are expressions.
    The post-state flag must justify a strict decrease. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Cases
open Schema
open Quantified.Cases (span integer decl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5300000

def atLocal (i : Nat) (ty := Ty.Bool) : Spec := ⟨.Local i,ty,span⟩
def literal (v : Bool) : Spec := ⟨.Bool v,.Bool,span⟩
def either (a b : Spec) : Spec := ⟨.Binary .Or a b,.Bool,span⟩
def clause (t : Spec) : Clause := ⟨t,.Inline,span⟩
def varDecl (name : String) (ty := Ty.Bool) (changeable := false) : LocalDecl :=
  ⟨.Source name 0,ty,false,changeable,span⟩

def option := Ty.Option .Bool
def predicate := either (atLocal 0) (atLocal 1)
def equality : Spec := ⟨.Binary .Eq (atLocal 2 option) (atLocal 2 option),.Bool,span⟩
def law : Lemma :=
  ⟨⟨"main","combine"⟩,[0,1,2],[varDecl "ready",varDecl "extra",varDecl "note" option],
    [clause (atLocal 0)],[clause predicate,clause equality],[],
    some [⟨.Assert predicate .Auto,0,span⟩],false,span⟩

def input := varDecl "input"
def active := varDecl "active" .Bool true
def rank (a b : String) : Spec := ⟨.If (atLocal 1) (integer a) (integer b),.MathInt,span⟩
def decision : Spec := ⟨.If (atLocal 0) (literal false) (literal true),.Bool,span⟩
def note (v : Spec) : Spec := ⟨.Some v,option,span⟩
def stmt (site : Nat) (kind : StmtKind) : Stmt := ⟨kind,site,span⟩
def use (v : Spec) := stmt 2 (.Ghost (.LemmaCall 0 [atLocal 1,v,note v]))
def assertion (v : Spec) := stmt 3 (.Ghost (.Assert (either (atLocal 1) v) .Auto))
def update (flag : Bool) := stmt 4 (.Assign ⟨1,[]⟩ (.Const (.Bool flag)))
def body (v : Spec) := [use v,assertion v,update false]
def loop (code : Block) (measures := [rank "1" "0"]) : Func :=
  decl "service" [input,active] [
    stmt 0 (.Let 1 (.Use (.Copy 0))),
    stmt 1 (.While [] (.Copy 1) [] measures code false),
    stmt 5 (.Return (some (.Const (.Bool true))))]
def relay : Func := {Quantified.Cases.caller with locals := [input,Quantified.Cases.out]}

def pkg (f : Func) (l := law) : Program :=
  let base := ValidatorBridge.Flow.Entry.Cases.pkg f
  {base with package := "compound",lemmas := [l],fns := base.fns ++ [relay]}

def examplePkg := pkg (loop (body decision))
def x := Term.var (.free 0 .Bool)
def selected : Term := .ite (x.eq .yes) .no .yes
def wrapped (t : Term) : Term := .node option .some (.cons t .nil)
def hintFor (id : Nat) (a b : Actual) : MapAt := fun _ _ _ j =>
  match j with
  | 0 => .slot id
  | 1 => a
  | _ => b

def hint := hintFor 2 (.expression selected (by cbv)) (.expression (wrapped selected) (by cbv))

theorem refusesOld : Transfer.scalar selected = false ∧ Transfer.scalar (wrapped selected) = false := by cbv

theorem types (p : Program) :
    check p [] [] 2 .Bool selected = true ∧ check p [] [] 3 option (wrapped selected) = true ∧
    check p [] [] 2 option (wrapped selected) = false ∧ check p [] [] 4 .MathInt selected = false := by cbv

def pack : Term := .fill 4 selected
def changed : Term := .set true pack (.int 3) .yes
def part : Term := .part changed (.int 1) (.int 4)
def loan : Term := .loan pack (.int 1) (.int 2)
def merged : Term := .splice pack (.int 1) (.int 2) loan
def choice : Term := .ite (x.eq .yes) part merged
def readBack : Term := .get .Bool choice (.int 2)

theorem sequences : check examplePkg [] [] 9 .Bool readBack = true ∧
    check examplePkg [] [] 9 (.Slice .Bool) choice = true ∧
    check examplePkg [] [] 9 (.Array .Bool 4) merged = true ∧
    check examplePkg [] [] 9 (.Array .MathInt 4) merged = false ∧
    check examplePkg [] [] 9 (.Slice .Bool) (.set true pack (.int 1) (.int 0)) = false := by cbv

theorem hidden : safe (.not (.prop false)) = false ∧
    safe (.test true (.bin .lt (.var (.bound 3)) (.int 4))) = false ∧
    safe (.node option .some (.cons (.var (.bound 0)) .nil)) = false ∧
    safe (.ite (.prop true) (.var (.bound 8)) .yes) = false ∧
    safe (.app 0 .nil) = false := by cbv

theorem witnessed :
    let v : Var := ⟨0,.Bool,.version 0 0⟩
    let field := Term.field 0 2 (.var (.free 3 (.Struct 0)))
    check examplePkg [v] [field.eq (.var v.name)] 1 .Bool field = true ∧
    check examplePkg [v] [] 8 .Bool field = false ∧
    check examplePkg [v] [field.eq (.var v.name)] 1 .MathInt field = false := by cbv

#print axioms refusesOld
#print axioms types
#print axioms sequences
#print axioms hidden
#print axioms witnessed
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Cases
