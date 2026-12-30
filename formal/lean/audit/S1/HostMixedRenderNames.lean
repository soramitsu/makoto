import DataGoalGen

/-! A rejecting renderer for the normal form of real_goals.rs and
    data_goal.rs. Recover free variables by position, and the binder
    spelling from the decoded local declaration and its version.
    This does not read or trust a proposed term from the observer. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

def member (p : Schema.Program) (i j : Nat) : Option String := do
  let some (.Struct d) := p.types[i]? | none
  let f ← d.fields[j]?
  return "f_" ++ f.name

def component (s : String) (origin : Option TypeOrigin) : String :=
  if origin.isNone && !s.startsWith "{fields#" then s else
  let hex := fun n => Char.ofNat (if n < 10 then 48 + n else 87 + n)
  String.ofList ('0' :: s.toUTF8.data.toList.flatMap fun b =>
    [hex (b.toNat / 16),hex (b.toNat % 16)])

def structureName (p : Schema.Program) (i : Nat) : Option String := do
  let some (.Struct d) := p.types[i]? | none
  return d.name.modName ++ "." ++ component d.name.name d.origin

def application (head : String) (args : List String) :=
  "(" ++ " ".intercalate (head::args) ++ ")"

def carrier (p : Schema.Program) : Ty → Option String
  | .Unit => some "Unit"
  | .Bool => some "Bool"
  | .Int _ | .MathInt => some "Int"
  | .Array t _ | .Seq t | .Slice t => do return application "List" [← carrier p t]
  | .Option t => do return application "Option" [← carrier p t]
  | .Struct i => structureName p i
  | _ => none

def role (f : Func) : Role → Option String
  | .version l k => do
    let localDecl ← f.locals[l]?
    match localDecl.origin with
    | .Source n 0 => return s!"x{k}_{n}"
    | .Source n j => return s!"x{k}s{j}_{n}"
    | .Temp n => return s!"t{n}_{k}"
  | .logical i "@lock_in" => some s!"lk{i}_in"
  | .logical i "@lock_out" => some s!"lk{i}_out"
  | .logical i n => some s!"b{i}_{n}"
  | .window i => some s!"w{i}"
  | .reply i => some s!"cr{i}"
  | .exit i => some s!"ex{i}"
  | .final i j => some s!"cw{i}_{j}"
  | .result => some "r0"

def binder (p : Schema.Program) (f : Func) (v : Var) : Option String := do
  return (← role f v.role) ++ ":" ++ (← carrier p v.ty)

def free : List Var → Raw.Full.Goal.Name → Option Nat
  | [],_ => none
  | x::xs,n => if x.name = n then some 0 else (free xs n).map Nat.succ

def parts : Term → Option (List Term)
  | .nil => some []
  | .cons a b => (parts b).map (a :: ·)
  | _ => none

theorem renderName {p : Schema.Program} {f : Func} {v : Var} {s : String}
    (ok : binder p f v = some s) :
    ∃ n c, role f v.role = some n ∧ carrier p v.ty = some c ∧ s = n ++ ":" ++ c := by
  simp only [binder,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨n,first,c,last,rfl⟩ := ok
  exact ⟨n,c,first,last,rfl⟩

theorem freeIndex {xs : List Var} {n : Raw.Full.Goal.Name} {i : Nat} (hit : free xs n = some i) :
    ∃ v, xs[i]? = some v ∧ v.name = n := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    rw [free] at hit
    split at hit
    · cases Option.some.inj hit
      exact ⟨x,rfl,by assumption⟩
    obtain ⟨j,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ih found

theorem unpacked {t : Term} {xs : List Term} (hit : parts t = some xs) :
    xs.foldr Term.cons Term.nil = t := by
  induction t generalizing xs <;> try contradiction
  case nil =>
    cases Option.some.inj hit
    rfl
  case cons a b _ ih =>
    obtain ⟨ys,good,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact congrArg (Term.cons a) (ih good)

#print axioms renderName
#print axioms freeIndex
#print axioms unpacked
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
