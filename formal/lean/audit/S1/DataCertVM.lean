import DataCertSteps
import DataGoalInstance
import DataGoalLevel
import DataGoalRule

/-! Checks by a compiled program, not by the kernel of Lean.
    `release` compares the questions of a released package with the raw goals of
    Ukehi and replays its certificates. `corpus` counts the obligations of a
    folder that have a question. -/
open Makoto.S1 Schema Raw Full Goal Cert NativeProof NativeProof.RawGround

private def fail {α : Type} (s : String) : IO α := throw (IO.userError s)

private def infixName : Infix → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .mod => "mod"
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"
  | .and => "and" | .or => "or" | .imp => "imp" | .iff => "iff"

private def spell : RawGround.Raw → String
  | .var i => s!"v{i}" | .int n => s!"i{n}" | .nat n => s!"n{n}"
  | .prop b => if b then "T" else "F" | .bool b => if b then "t" else "f" | .unit => "u"
  | .const s => s
  | .app f xs => s!"({" ".intercalate (spell f::xs.map spell)})"
  | .unary op a => s!"({match op with | .neg => "neg" | .notP => "not" | .notB => "bnot"} {spell a})"
  | .infixOp op a b => s!"({infixName op} {spell a} {spell b})"
  | .ite _ c a b => s!"(ite {spell c} {spell a} {spell b})"
  | _ => "?"

private def kindName : BinderRead.Kind → String
  | .int => "Int" | .bool => "Bool" | .prop => "Prop" | _ => "?"

private def shown (q : Question) : String :=
  s!"[{" ".intercalate (q.decls.map fun x => s!"{x.1}:{kindName x.2}")}] [{" ".intercalate (q.premises.map spell)}] {spell q.claim}"

/-- No product of two terms that are not literals. -/
private def flat : Term → Bool
  | .bin .mul (.int _) a | .bin .mul a (.int _) => flat a
  | .bin .mul _ _ => false
  | .bin _ a b | .word _ _ _ a b => flat a && flat b
  | .not a | .neg a | .bnot a | .test _ a | .pow a => flat a
  | .ite a b c => flat a && flat b && flat c
  | _ => true

/-- `expand_with_cuts` in `lower.rs` ends a branch when a new row contradicts an
    earlier one: opposite coefficients, and constants with a negative sum. The
    theorems hold for every choice of these stops. With another choice the
    matrices differ from those of the compiler, so its weights may be refused.
    The other two stops of `lower.rs` are not repeated here. -/
private def opposed (width : Nat) (marks : Prefix.Marks) : Bool :=
  let columns := (List.range width).map (·+1)
  let signed := fun (m : NativeProof.Row × Bool) (i : Nat) => if m.2 then m.1 i else (if i = 0 then -1 else 0) - m.1 i
  let narrow := fun (m : NativeProof.Row × Bool) => columns.all fun i => m.1 i ≠ -(2^127 : Int)
  match marks.reverse with
  | [] => false
  | last::earlier => narrow last && columns.any (signed last · ≠ 0) && earlier.any fun m =>
      narrow m && columns.all (fun i => signed m i = -signed last i) && signed m 0 + signed last 0 < 0

private def read (file : System.FilePath) : IO Program := do
  let some p := Raw.decode (← IO.FS.readBinFile file).data.toList | fail s!"Core {file}"
  return p

/-- Lines of `goals.txt`: the identities of the variables, the selector and the goal of Ukehi. -/
private def release (folder : System.FilePath) (functions : List String) : IO Bool := do
  let p ← read (folder/"core.json")
  let mut all : List (String × Obligation) := []
  for name in functions do
    let some f := p.fns.find? (·.name.name = name) | fail "function"
    let some gs := goals p f | fail "obligations"
    all := all ++ gs.map (name,·)
  -- The premises about the program: its static check, its calls, and no obligations elsewhere.
  if !Calls.accepts handed p then fail "static check"
  if !layered p then fail "cycle of calls"
  for f in p.fns do
    if f.body.isSome && !functions.contains f.name.name && (goals p f).map (·.length) ≠ some 0 then
      fail s!"obligations of {f.name.name}"
  let lines := (← IO.FS.lines (folder/"goals.txt")).toList
  if lines.length ≠ all.length then fail s!"{all.length} obligations, Ukehi {lines.length}"
  let mut good := true
  for (i,(function,g),line) in (List.range all.length).zip (all.zip lines) do
    let names::selector::rest := line.splitOn " " | fail "line"
    let some names := (names.splitOn ",").mapM (·.toNat?) | fail "identities"
    let ids := fun x => (names[g.binders.findIdx (·.id = x)]?).getD 0
    let some q := question ids (fun _ => true) 32 g | fail s!"no question for {i}"
    let same := shown q = " ".intercalate rest
    let mut verdict := "another selector"
    if selector = "direct" then
      let bytes := (← IO.FS.readBinFile (folder/s!"{i}.cert")).data.toList
      verdict := match EvidenceRead.read bytes with
        | none => "refused"
        | some seen =>
          let keep := fun j => (g.hyps[j]?).all flat
          let c : Certificate := {ids, keep, hints := ⟨opposed (g.binders.length+64),fun _ _ => false,fun _ => false⟩, kernelFuel := 16384, expected := seen.toExpected, bytes}
          if c.covers Steps.checker g then "accepted" else "refused"
    good := good && same && verdict ≠ "refused"
    IO.println s!"{function}.{i} {if same then "the goal of Ukehi" else "ANOTHER GOAL"}, {selector}, {verdict}"
    if !same then IO.println s!"  Lean  {shown q}\n  Ukehi {" ".intercalate rest}"
  return good

private def subterms : Term → List Term
  | .bin _ a b | .word _ _ _ a b | .cons a b | .get _ a b => [a,b]
  | .not a | .neg a | .bnot a | .test _ a | .pow a | .len a | .all _ _ a | .fill _ a | .node _ _ a => [a]
  | .ite a b c | .set _ a b c => [a,b,c]
  | _ => []

private theorem subterms_less {a t : Term} (h : a ∈ subterms t) : sizeOf a < sizeOf t := by
  unfold subterms at h
  split at h <;> simp at h
  all_goals rcases h with rfl | rfl | rfl
  all_goals simp
  all_goals omega

/-- Every innermost refused part of a term, with its reason. -/
private def why (xs : List Var) (t : Term) : List String :=
  if (term xs id 32 t).isSome then [] else
  match (subterms t).attach.flatMap fun ⟨a,_⟩ => why xs a with
  | [] => [match t with
    | .bin .eq _ _ | .bin .ne _ _ => "equality of formulas"
    | .ite .. => "conditional formula"
    | .int _ => "wide literal"
    | .var (.free _ .Unit) => "unit variable"
    | .node .. | .all .. | .len _ | .get .. | .set .. | .fill .. | .nil | .cons .. => "aggregate"
    | _ => "depth or kind"]
  | found => found
termination_by t
decreasing_by exact subterms_less ‹_›

private def corpus (folder : System.FilePath) : IO Unit := do
  let files := ((← folder.readDir).toList.map (·.fileName)).mergeSort (· ≤ ·)
  let mut rows : List (String × Nat × Nat) := []
  let mut reasons : List (String × Nat) := []
  for file in files.filter (·.endsWith ".goals") do
    let name := (file.dropEnd 6).toString
    let p ← read (folder/(name ++ ".json"))
    let mut all := 0
    let mut asked := 0
    for f in p.fns do
      if f.body.isSome then
        let some gs := goals p f | fail s!"{name}: no obligations"
        for g in gs do
          all := all+1
          match question id (fun _ => true) 32 g with
          | some _ => asked := asked+1
          | none =>
            let found := match g.binders.mapM (declare id) with
              | none => ["binder"]
              | some ds => if (MixedDeclarations.initialize ds 0).isNone then ["declarations"] else
                (g.claim::g.hyps).flatMap (why g.binders)
            let reason := " and ".intercalate (found.eraseDups.mergeSort (· ≤ ·))
            if reason.isEmpty then fail s!"{name}: no reason"
            reasons := match reasons.find? (·.1 = reason) with
              | some (_,n) => (reason,n+1)::reasons.filter (·.1 ≠ reason)
              | none => (reason,1)::reasons
    rows := (name,all,asked)::rows
  for (name,all,asked) in rows.reverse do IO.println s!"{name}: {all} obligations, {asked} with a question"
  for (reason,n) in reasons.mergeSort (fun a b => a.1 ≤ b.1) do IO.println s!"refused for {reason}: {n}"

def main (args : List String) : IO UInt32 := do
  match args with
  | "release"::folder::functions => return if ← release folder functions then 0 else 1
  | ["corpus",folder] => corpus folder; return 0
  | _ => fail "usage: DataCertVM release FOLDER FUNCTION... | corpus FOLDER"
