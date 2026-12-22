import NestedLoanProgram

/-! Project the user-defined function table and the two positive
slice-length requirements. The endpoint theorems also check the
specific bodies, type table and four parameter types. -/
namespace Makoto.S1.Loans.Nested.Fixture.Bridge
open Regions.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private def positive : Schema.Clause → Option Nat
  | ⟨⟨.Binary .Gt
      ⟨.SeqLen ⟨.View ⟨.Local i, .Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩,.MathInt,_⟩
      ⟨.Int "0",.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩ => some i
  | _ => none

def requirements : List Schema.Clause → Option Bool
  | [] => some false
  | [a,d] => do
    guard (positive a == some 0 && positive d == some 3)
    return true
  | _ => none

private def user (f : Schema.Func) (name : String) : Bool :=
  f.name.modName == "main" && f.name.name == name &&
  !f.mayDiverge && f.intrinsic.isNone && f.ensures.isEmpty && f.decreases.isEmpty &&
  f.traitContract.isNone && f.contractCases.isEmpty && f.effects.isEmpty &&
  f.locals.all (fun l => !l.ghost) && (match f.ret with | .Unit => true | _ => false)

private def modes (f : Schema.Func) := f.params.map fun p => (p.localId,p.mode)

/-- This checks the header, the contract syntax and main. The two
actual modelled nontrivial bodies are produced by Regions.Core.routine. -/
def project (p : Schema.Program) : Option (Bool × Context × Routine) := do
  let [a,b,c,d,e,h,f,m] := p.fns | none
  guard (p.entry == some 7 && [a,b,c,d,e].all (fun i => i.intrinsic.isSome && i.body.isNone))
  guard (user h "put" && user f "fan" && user m "main")
  guard (modes h == [(0,.RefMut),(1,.RefMut),(2,.RefMut),(3,.Ref)] &&
    modes f == [(0,.RefMut)] && m.params.isEmpty)
  guard (m.locals.isEmpty && m.requires.isEmpty && f.requires.isEmpty)
  let some [⟨.Return none,0,_⟩] := m.body | none
  let some [_,_,_,⟨.Call _ _ _ _,3,_⟩,⟨.Return none,4,_⟩] := f.body | none
  let copy ← requirements h.requires
  match copy, (h.locals.map Schema.LocalDecl.ty : List Schema.Ty) with
  | false, [.Slice (.Int .U8),.Int .U8,.Int .U8,.Slice (.Int .U8)]
  | true, [.Slice (.Int .U8),.Int .U8,.Int .U8,.Slice (.Int .U8),
       .Int .Usize,.Int .Usize,.Int .U8] =>
    return (copy,← context p,← Regions.Core.routine p 6)
  | _,_ => none

private theorem byteInj {x y : UInt8} : byte x = byte y ↔ x = y := by
  constructor
  · intro h
    simp [byte,Value.num] at h
    exact UInt8.toNat_inj.mp (by omega)
  · exact congrArg byte

theorem inputUnique {x y u v : Row} (same : input x y = input u v) :
    x = u ∧ y = v := by
  have h := congrFun same 0
  cases x; cases y; cases u; cases v
  simp [input,Row.value,byteInj] at h
  rcases h with ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  exact ⟨rfl,rfl⟩

def Full (env : Environment) (ctx : Context) (copy : Bool) (f : Routine) :=
  AllGoals env ∧ Makoto.S1.Correct env ∧
  ∀ x y, let body := (env.lookup 6).body
    let start := some (input x y)
    Terminates env body start ∧
    (∃ t g, Run env body start (some t) (.ret .unit) g ∧ g ∧ CallerResult ctx f copy x y t) ∧
    ∀ out flow g, Run env body start out flow g →
      g ∧ (flow = .cut ∨ ∃ t, out = some t ∧ flow = .ret .unit ∧ CallerResult ctx f copy x y t)

theorem full {ctx : Context} {row defn : Schema.StructDef} (decl : Declared ctx row defn)
    (copy : Bool) :
    Full (program ctx copy (code copy 2 2)) ctx copy (code copy 2 2) := by
  have sound := correct decl copy
  refine ⟨allGoals decl copy,sound,?_⟩
  intro x y
  let env := program ctx copy (code copy 2 2)
  let initial := some (input x y)
  have pre : (env.lookup 6).pre initial := ⟨x,y,rfl⟩
  have unique {out : Option Frame} {v : Value} (h : (env.lookup 6).post initial out v) :
      ∃ t, out = some t ∧ v = .unit ∧ CallerResult ctx (code copy 2 2) copy x y t := by
    obtain ⟨u,w,t,eq,rest⟩ := h
    obtain ⟨rfl,rfl⟩ := inputUnique (Option.some.inj eq)
    exact ⟨t,rest⟩
  obtain ⟨term,out,v,g,run,ok,post⟩ := sound.total 6 initial pre rfl
  obtain ⟨t,rfl,rfl,result⟩ := unique post
  refine ⟨term,⟨_,_,run,ok,result⟩,?_⟩
  intro u flow guard reached
  obtain ⟨safe,cut | ⟨w,rfl,posted⟩⟩ := sound.safe _ _ pre _ _ _ reached
  · exact ⟨safe,.inl cut⟩
  · obtain ⟨r,rfl,rfl,res⟩ := unique posted
    exact ⟨safe,.inr ⟨r,rfl,rfl,res⟩⟩

end Makoto.S1.Loans.Nested.Fixture.Bridge
