import TaskProgram
import SchemaSyntax

/-!
Read one family of spawn/join routines from typed Core. A parent invokes
a capture-free closure that calls a constant worker. Check both switches
inserted by the frontend and follow each callee index into its declaration.
The interpretation contracts administrative lets and the closure call.
It describes the parent routine, before main discards the returned number.
-/

namespace Makoto.S1.TaskProgram

open Schema

private def ordinary (f : Func) (effects : List Effect) :=
  !f.isPublic && !f.test && !f.mayDiverge && f.params.isEmpty && f.intrinsic.isNone &&
  f.requires.isEmpty && f.decreases.isEmpty && f.contractCases.isEmpty &&
  f.traitContract.isNone && f.effects == effects &&
  f.locals.all (fun l => !l.ghost && !l.isMutable)

private def number (s : String) : Option Nat := do
  let n := s.toList.foldl (fun n c => n * 10 + (c.toNat - 48)) 0
  guard (n < 2^64 && toString n == s)
  return n

private def literal (f : Func) : Option Nat := do
  guard (ordinary f [] && f.locals.isEmpty)
  let .Int .U64 := f.ret | none
  let some [⟨.Return (some (.Const (.Int v .U64))),0,_⟩] := f.body | none
  let [⟨⟨.Binary .Eq ⟨.Lift ⟨.Result,.Int .U64,_⟩,.MathInt,_⟩
        ⟨.Int bound,.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩] := f.ensures | none
  guard (bound == v)
  number v

private def closureValue (p : Schema.Program) (closure : Nat) : Option Nat := do
  let f ← p.fns[closure]?
  guard (ordinary f [] && f.ensures.isEmpty)
  let .Int .U64 := f.ret | none
  let [Ty.Int .U64] := f.locals.map (·.ty) | none
  let some [⟨.Call (some 0) (.Fn w) [] [],0,_⟩,
    ⟨.Return (some (.Copy 0)),1,_⟩] := f.body | none
  literal (← p.fns[w]?)

/-- In the emitted intrinsic, the postcondition of task_join is True.
    The worker's more precise result follows separately from its body. -/
private def consumer (f : Func) : Bool :=
  match f.intrinsic, f.ret, f.params, f.locals, f.ensures with
  | some (.Sync .TaskJoin), .Int .U64, [⟨0,.Value⟩],
      [⟨_,.Task (.Int .U64),false,false,_⟩], [⟨⟨.Bool true,.Bool,_⟩,.Intrinsic,_⟩] =>
      f.body.isNone && f.effects == [.Thread] && !f.mayDiverge && f.requires.isEmpty &&
        f.contractCases.isEmpty && f.traitContract.isNone && f.decreases.isEmpty
  | _,_,_,_,_ => false

private def resultType : List TypeDef → Bool
  | [.Struct ⟨⟨"prelude","AllocError"⟩,[],true,false,none,_⟩,
     .Enum ⟨_,["Ok","Err"],[[.Task (.Int .U64)],[.Struct 0]],some .Instance,_⟩] => true
  | _ => false

private def convert : StmtKind → Bool
  | .Switch (.Move 0)
      [⟨.Bind 1 [some 1],[⟨.Let 2 (.Variant 1 0 [.Move 1]),2,_⟩]⟩,
       ⟨.None,[⟨.Let 3 (.Struct 0 []),3,_⟩,
          ⟨.Let 2 (.Variant 1 1 [.Copy 3]),4,_⟩]⟩] => true
  | _ => false

private def consume : StmtKind → Option (Nat × String)
  | .Switch (.Move 2)
      [⟨.Bind 0 [some 5],[⟨.Call (some 6) (.Fn j) [.Value (.Move 5)] [],6,_⟩,
          ⟨.Let 4 (.Use (.Copy 6)),7,_⟩]⟩,
       ⟨.Bind 1 [none],[⟨.Let 4 (.Use (.Const (.Int fallback .U64))),8,_⟩]⟩] =>
    some (j,fallback)
  | _ => none

/-- Keep the actual closure index available for execution of the
    child in the full call interpreter. -/
def launch (p : Schema.Program) : Option (Nat × Nat) := do
  guard (resultType p.types)
  let main ← p.fns[← p.entry]?
  guard (ordinary main [.Alloc,.Thread] && main.ensures.isEmpty)
  let .Unit := main.ret | none
  let [Ty.Int .U64,.Int .U64] := main.locals.map (·.ty) | none
  let some [⟨.Call (some 0) (.Fn parentId) [] [],0,_⟩,
    ⟨.Let 1 (.Use (.Copy 0)),1,_⟩,⟨.Return none,2,_⟩] := main.body | none
  let f ← p.fns[parentId]?
  guard (ordinary f [.Alloc,.Thread] && f.ensures.isEmpty)
  let .Int .U64 := f.ret | none
  let [Ty.Option (.Task (.Int .U64)),.Task (.Int .U64),.Enum 1,.Struct 0,
      .Int .U64,.Task (.Int .U64),.Int .U64] := f.locals.map (·.ty) | none
  let some [⟨.Spawn 0 closure [],0,_⟩,⟨conversion,1,_⟩,⟨use,5,_⟩,
    ⟨.Return (some (.Copy 4)),9,_⟩] := f.body | none
  guard (convert conversion)
  let (j,fallback) ← consume use
  guard (consumer (← p.fns[j]?))
  return (closure,← number fallback)

def extract (p : Schema.Program) : Option Plan := do
  let (closure,fallback) ← launch p
  return ⟨← closureValue p closure,fallback⟩

/-- A successful projection selects the two-body task interpretation. -/
def Interprets (p : Schema.Program) (out : Tasks.State Frame Nat Fault) :=
  ∃ plan, extract p = some plan ∧ Tasks.Reachable (model plan) (boot plan) out

theorem checked_execution {p : Schema.Program} {plan : Plan} (checked : extract p = some plan)
    {out : Tasks.State Frame Nat Fault} (run : Interprets p out) :
    properties plan out := by
  obtain ⟨_,same,trace⟩ := run
  cases Option.some.inj (same.symm.trans checked)
  exact execution _ trace

theorem checked_result {p : Schema.Program} {plan : Plan} (checked : extract p = some plan)
    {v : Nat} (run : Interprets p (.exit v)) : v = plan.fallback ∨ v = plan.value := by
  obtain ⟨_,same,trace⟩ := run
  cases Option.some.inj (same.symm.trans checked)
  exact result _ trace

end Makoto.S1.TaskProgram
