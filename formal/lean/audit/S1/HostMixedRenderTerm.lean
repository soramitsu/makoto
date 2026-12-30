import HostMixedRenderNames
import HostQuestionFixed

/-! Supported constructors of the Windows questions. Reject unbound
    variables, malformed argument lists, exhaustion and every unknown
    operation. An Option match must list both variants in order with
    the same scrutinee and the generator's false fallback. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

def opcode : Raw.Full.Goal.Op → Option String
  | .add => some "add" | .sub => some "sub" | .mul => some "mul"
  | .eq => some "eq" | .ne => some "ne" | .lt => some "lt"
  | .le => some "le" | .gt => some "gt" | .ge => some "ge"
  | .and => some "and" | .or => some "or" | .imp => some "imp"
  | .iff => some "iff" | .div => some "div" | .mod => some "mod"
  | .tdiv => some "Int.tdiv" | .tmod => some "Int.tmod"
  | _ => none

def bits : Raw.Full.Goal.Op → Option String
  | .band => some "Makoto.band" | .bor => some "Makoto.bor" | .bxor => some "Makoto.bxor"
  | _ => none

def branch : Term → Bool
  | .prop _ => true
  | .not a => branch a
  | .bin op a b => match op with
    | .and | .or | .imp | .iff => branch a && branch b
    | .eq | .ne | .lt | .le | .gt | .ge => true
    | _ => false
  | _ => false

def atom (xs : List Var) (ys : List Nat) : Raw.Full.Goal.Name → Option String
  | .bound j => do
    let n ← ys.reverse.findIdx? (· == j)
    return s!"q{ys.length-1-n}"
  | .free j ty => do
    let n ← free xs (.free j ty)
    return s!"v{n}"

def expr (p : Schema.Program) (xs : List Var) : Nat → List Nat → Term → Option String
  | 0,_,_ => none
  | n+1,ys,t => do
    let sub := expr p xs n ys
    match t with
    | .var v => atom xs ys v
    | .int i => return s!"i{i}"
    | .prop b => return if b then "T" else "F"
    | .node .Bool (.bool b) .nil => return if b then "t" else "f"
    | .node .Unit .unit .nil => return "u"
    | .node (.Array ty _) .list a | .node (.Slice ty) .list a | .node (.Seq ty) .list a =>
      return application "list" ((← carrier p ty) :: (← (← parts a).mapM sub))
    | .node (.Option ty) .none .nil => return application "none" [← carrier p ty]
    | .node (.Option _) .some (.cons a .nil) => return application "some" [← sub a]
    | .node (.Struct i) .record a =>
      let fields ← (← parts a).zipIdx.mapM fun (v,j) => do
        return application (← member p i j) [← sub v]
      let some (.Struct s) := p.types[i]? | none
      guard (s.fields.length = fields.length)
      return application "struct" ((← structureName p i)::fields)
    | .bin op a b => return application (← opcode op) [← sub a,← sub b]
    | .word op w s a b =>
      return application (← bits op) [s!"n{w}",if s then "t" else "f",← sub a,← sub b]
    | .neg a => return application "neg" [← sub a]
    | .not a => return application "not" [← sub a]
    | .test false a => return application "decide" [← sub a]
    | .ite c a b =>
      guard (branch c)
      return application "ite" [← sub c,← sub a,← sub b]
    | .all x ty a =>
      let name := if x % 2 = 0 then "w" else "b"
      let inner ← expr p xs n (ys ++ [x]) a
      return application "all" [s!"{name}{x/2}:" ++ (← carrier p ty),inner]
    | .len a => return application "Makoto.Seq.len" [← sub a]
    | .get _ a i => return application "Makoto.Seq.get" [← sub a,← sub i]
    | .set false a i v => return application "Makoto.Seq.update" [← sub a,← sub i,← sub v]
    | .fill k a => return application "List.replicate" [s!"n{k}",← sub a]
    | .field i j a => return application "proj" [← member p i j,← sub a]
    | .update i j a v => return application "with" [← sub a,← member p i j,← sub v]
    | .isSome a => return application "Option.isSome" [← sub a]
    | .app i a =>
      let fn ← match p.specFns[i]? with
        | some f => some (application "fn" [f.name.modName ++ "." ++ f.name.name])
        | none => HostQuestions.Fixed.symbol p i
      return application fn (← (← parts a).mapM sub)
    | .part a i j => return application "Makoto.Seq.subrange" [← sub a,← sub i,← sub j]
    | .loan a i j => return application "Makoto.V2.list_slice" [← sub a,← sub i,← sub j]
    | .splice a i j v =>
      return application "Makoto.V2.list_splice" [← sub a,← sub i,← sub j,← sub v]
    | .pick (.Option ty) (some 1) (some x) s a (.pick (.Option u) (some 0) none r b (.prop false)) =>
      guard (ty = u ∧ r = s)
      let arm ← expr p xs n (ys ++ [x]) a
      return application "match" [← sub s,application s!"some:b{x/2}" [arm],
        application "none" [← sub b]]
    | _ => none

theorem closedName (i : Nat) : atom [] [] (.bound i) = none := rfl

theorem reference {xs : List Var} {ys : List Nat} {j : Nat} {ty : Schema.Ty} {s : String}
    (ok : atom xs ys (.free j ty) = some s) :
    ∃ (i : Nat) (v : Var), xs[i]? = some v ∧ v.name = .free j ty ∧ s = s!"v{i}" := by
  simp only [atom,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨i,hit,rfl⟩ := ok
  obtain ⟨v,atV,eq⟩ := freeIndex hit
  exact ⟨i,v,atV,eq,rfl⟩

theorem examples (p : Schema.Program) (n i : Nat) (ty : Schema.Ty) :
    expr p [] n [] (.var (.free i ty)) = none := by
  cases n <;> rfl

#print axioms closedName
#print axioms reference
#print axioms examples
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
