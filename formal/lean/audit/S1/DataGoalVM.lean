import DataGoalStated
import DataGoalRows
import DataBytes

/-! Print the obligations of the Lean generator in the format of
    `data_goal.rs`, and compare them line by line with those of Ukehi. -/
open Makoto.S1 Schema Raw Full Goal

deriving instance Repr for Span, QName, TypeOrigin, LocalOrigin, ClauseOrigin, ParamMode, Effect, IntTy, SpecBinOp,
  MachineOp, UnOp, BinOp, HeapOp, SyncOp, HostOp, Intrinsic, Ty, FieldDef, StructDef, EnumDef, LocalDecl, Param
deriving instance Repr for Spec, SpecKind, Binder, SpecArm, SpecPattern
deriving instance Repr for RefineDef, TypeDef, ConstDef, Clause, SpecFn, TraitContract, ExampleArg, Example, Hint
deriving instance Repr for GhostStmt, GhostKind, GhostArm
deriving instance Repr for Lemma, ConstVal, Operand, Proj, Place, Arg, Pattern, Callee, Rvalue
deriving instance Repr for Stmt, StmtKind, SwitchArm
deriving instance Repr for Func, Program

private def fail {α : Type} (s : String) : IO α := throw (IO.userError s)

private def spelled (f : Func) (x : Var) : String :=
  match x.role with
  | .result => "r0"
  | .exit site => s!"ex{site}"
  | .reply site => s!"cr{site}"
  | .window site => s!"w{site}"
  | .final site j => s!"cw{site}_{j}"
  | .version l k => match (f.locals[l]?).map (·.origin) with
    | some (LocalOrigin.Source n 0) => s!"x{k}_{n}"
    | some (LocalOrigin.Source n s) => s!"x{k}s{s}_{n}"
    | some (LocalOrigin.Temp n) => s!"t{n}_{k}"
    | none => "?"
  | .logical i n => s!"b{i}_{n}"

/-- Ukehi encodes synthetic type names and the private carrier of a
    structure invariant with a leading zero and two digits per UTF-8 byte. -/
private def typeComponent (name : String) (origin : Option TypeOrigin) : String :=
  if origin.isNone && !name.startsWith "{fields#" then name else
    let digit := fun n => Char.ofNat (if n < 10 then 48 + n else 87 + n)
    String.ofList ('0' :: name.toUTF8.data.toList.flatMap fun b =>
      [digit (b.toNat / 16),digit (b.toNat % 16)])

private def entity (p : Program) (i : Nat) : String :=
  match p.types[i]? with
  | some (.Struct d) => s!"{d.name.modName}.{typeComponent d.name.name d.origin}"
  | some (.Enum d) => s!"{d.name.modName}.{typeComponent d.name.name d.origin}"
  | _ => "?"

private def carrier (p : Program) : Ty → String
  | .Unit => "Unit" | .Bool => "Bool" | .Int _ | .MathInt => "Int"
  | .Array t _ | .Slice t | .Seq t => s!"(List {carrier p t})"
  | .Option t => s!"(Option {carrier p t})"
  | .Box t => carrier p t
  | .Struct i | .Enum i => entity p i
  | _ => "?"

private def member (p : Program) (i j : Nat) : String :=
  match p.types[i]? with
  | some (.Struct d) => match d.fields[j]? with | some f => s!"f_{f.name}" | none => "?"
  | _ => "?"

private def constructor (p : Program) (i k : Nat) : String :=
  match p.types[i]? with
  | some (.Enum d) => s!"{entity p i}.{(d.variants[k]?).getD "?"}"
  | _ => "?"

private def helper (p : Program) (i : Nat) (kind tail : String) : String :=
  match p.types[i]? with
  | some (.Enum d) => s!"MakotoPkg.m_{d.name.modName}.{kind}_{typeComponent d.name.name d.origin}{tail}"
  | _ => "?"

private def spread (head : String) (xs : List String) : String := s!"({" ".intercalate (head::xs)})"
private def applied (head : String) (xs : List String) : String := if xs.isEmpty then head else spread head xs

/-- The number bounds the depth. Past it the text is `?`, as for a type that has
    no default here. -/
private def fallback (p : Program) : Nat → Ty → String
  | 0,_ => "?"
  | _,.Unit => "u" | _,.Bool => "f" | _,.Int _ | _,.MathInt => "i0"
  | _,.Array t _ | _,.Slice t | _,.Seq t => s!"(list {carrier p t})"
  | _,.Option t => s!"(none {carrier p t})"
  | n+1,.Box t => fallback p n t
  | n+1,.Struct i => match p.types[i]? with
    | some (.Struct d) => spread s!"struct {entity p i}" (d.fields.map fun f => s!"(f_{f.name} {fallback p n f.ty})")
    | _ => "?"
  | n+1,.Enum i => match p.types[i]? with
    | some (.Enum d) => applied (constructor p i 0) (((d.payloads[0]?).getD []).map (fallback p n))
    | _ => "?"
  | _,_ => "?"

private def listed : Term → List Term
  | .cons a b => a::listed b
  | _ => []

/-- Formulas that Ukehi decides by their structure. -/
private def decidable : Term → Bool
  | .prop _ => true
  | .not a => decidable a
  | .bin op a b => match op with
    | .and | .or | .imp | .iff => decidable a && decidable b
    | .eq | .ne | .lt | .le | .gt | .ge => true
    | _ => false
  | _ => false

private def named : Goal.Op → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .mod => "mod"
  | .tdiv => "Int.tdiv" | .tmod => "Int.tmod"
  | .band => "Makoto.band" | .bor => "Makoto.bor" | .bxor => "Makoto.bxor"
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"
  | .and => "and" | .or => "or" | .imp => "imp" | .iff => "iff"

/-- The arms of a `match`. The term after them is not printed. It is the
    default of an exhaustive match. -/
private def arms (p : Program) (print : List Nat → Term → String) (ys : List Nat) (ty : Ty) : Term → Option (List String)
  | .pick _ k x _ a rest => do
    let shown := print (match x with | some x => ys ++ [x] | none => ys) a
    let head ← match k,x,ty with
      | none,none,_ => some "_"
      | some 0,none,.Option _ => some "none"
      | some 1,none,.Option _ => some "some"
      | some 1,some x,.Option _ => some s!"some:b{x/2}"
      | some k,none,.Enum i => some (constructor p i k)
      | _,_,_ => none
    return s!" ({head} {shown})"::(← arms p print ys ty rest)
  | _ => some []

/-- `xs` are the binders of the goal, `ys` the quantifiers around the term. The
    number bounds the depth, as in `fallback`. -/
private def termWith (extra : Program → Nat → Option String) (p : Program) (xs : List Var) : Nat → List Nat → Term → String
  | 0,_,_ => "?"
  | n+1,ys,t =>
  let on := termWith extra p xs n ys
  let quantified := fun (name : String) (x : Nat) (ty : Ty) (a : Term) =>
    s!"({name} {if x % 2 = 0 then "w" else "b"}{x/2}:{carrier p ty} {termWith extra p xs n (ys ++ [x]) a})"
  match t with
  | .var (.bound x) => match ys.reverse.findIdx? (· = x) with | some i => s!"q{ys.length-1-i}" | none => "?"
  | .var x => match xs.findIdx? (·.name = x) with | some i => s!"v{i}" | none => "?"
  | .int n => s!"i{n}"
  | .prop b => if b then "T" else "F"
  | .node ty l a => match ty,l with
    | _,.bool b => if b then "t" else "f"
    | _,.unit => "u"
    | .Array t _,.list | .Slice t,.list | .Seq t,.list => spread "list" (carrier p t::(listed a).map on)
    | .Option t,.none => s!"(none {carrier p t})"
    | .Option _,.some => spread "some" ((listed a).map on)
    | .Struct i,.record => spread s!"struct {entity p i}" ((listed a).zipIdx.map fun (a,j) => s!"({member p i j} {on a})")
    | .Enum i,.variant k => applied (constructor p i k) ((listed a).map on)
    | _,_ => "?"
  | .bin op a b => s!"({named op} {on a} {on b})"
  | .word op w sg a b => s!"({named op} n{w} {if sg then "t" else "f"} {on a} {on b})"
  | .not a => s!"(not {on a})"
  | .neg a => s!"(neg {on a})"
  | .bnot a => s!"(bnot {on a})"
  | .test classical a => s!"({if classical then "Makoto.toBool" else "decide"} {on a})"
  | .pow a => s!"(Makoto.pow2 {on a})"
  | .ite c a b => s!"({if decidable c then "ite" else "cite"} {on c} {on a} {on b})"
  | .all x ty a => quantified "all" x ty a
  | .any x ty a => quantified "any" x ty a
  | .len a => s!"(Makoto.Seq.len {on a})"
  | .get _ a i => s!"(Makoto.Seq.get {on a} {on i})"
  | .set back a i v => s!"({if back then "Makoto.V2.list_set" else "Makoto.Seq.update"} {on a} {on i} {on v})"
  | .fill n a => s!"(List.replicate n{n} {on a})"
  | .field i j a => s!"(proj {member p i j} {on a})"
  | .update i j a v => s!"(with {on a} {member p i j} {on v})"
  | .isSome a => s!"(Option.isSome {on a})"
  | .tag i a => s!"({helper p i "tag" ""} {on a})"
  | .payload (.Option t) _ _ a => s!"(Option.getD {on a} {fallback p 100000 t})"
  | .payload (.Enum i) k j a => s!"({helper p i "field" s!"_{k}_{j}"} {on a})"
  | .app i a => match p.specFns[i]? with
    | some g => s!"((fn {g.name.modName}.{g.name.name}) {" ".intercalate ((listed a).map on)})"
    | none => match extra p i with
      | some name => s!"({name} {" ".intercalate ((listed a).map on)})"
      | none => "?"
  | .part a i j => s!"(Makoto.Seq.subrange {on a} {on i} {on j})"
  | .loan a i j => s!"(Makoto.V2.list_slice {on a} {on i} {on j})"
  | .splice a i j w => s!"(Makoto.V2.list_splice {on a} {on i} {on j} {on w})"
  | .pick ty _ _ s _ _ => match arms p (termWith extra p xs n) ys ty t with
    | some as => s!"(match {on s}{String.join as})"
    | none => "?"
  | .payload .. | .nil | .cons .. => "?"

private def term := termWith (fun _ _ => none)

private def word : Class → String
  | .overflow => "overflow" | .divZero => "div_zero" | .shift => "shift" | .bounds => "bounds"
  | .variant => "variant" | .unreachable => "unreachable" | .postcondition => "postcondition" | .precondition => "precondition"
  | .invariantEntry => "invariant_entry" | .invariantPreserved => "invariant_preserved"
  | .termination => "termination" | .specWf => "spec_wf" | .assertion => "assert"
  | .lemmaLaw => "lemma_law"

/-- Each obligation with its number within the site and class. -/
private def labelled (binder : Func → Var → String) (extra : Program → Nat → Option String) (p : Program) (f : Func)
    (gs : List (String × Obligation)) : List String := Id.run do
  let mut seen : List (Option Nat × String) := []
  let mut out := []
  for (label,g) in gs do
    let key := (g.site,label)
    let n := seen.count key+1
    seen := key::seen
    let place := match g.site with | none => "d" | some i => s!"s{i}"
    let xs := g.binders.map fun x => s!"{binder f x}:{carrier p x.ty}"
    out := s!"#{place}.{label}.{n} [{" ".intercalate xs}] [{" ".intercalate (g.hyps.map (termWith extra p g.binders 100000 []))}] {termWith extra p g.binders 100000 [] g.claim}"::out
  return out.reverse

private def shownWith (extra : Program → Nat → Option String) (p : Program) (f : Func)
    (gs : List Obligation) : List String :=
  labelled spelled extra p f (gs.map fun g => (word g.cls,g))

private def shown := shownWith (fun _ _ => none)

private def functions (text : String) : List (Nat × List String) :=
  let add := fun (acc : List (Nat × List String)) (line : String) =>
    if line.startsWith "function " then (((line.drop 9).toString.toNat?).getD 0,[])::acc else match acc with
      | (i,xs)::rest => (i,line::xs)::rest
      | [] => acc
  (((text.splitOn "\n").filter (· != "")).foldl add []).reverse.map fun (i,xs) => (i,xs.reverse)

private def explain (ours theirs : List String) : String :=
  match (ours.zip theirs).find? fun (a,b) => a != b with
  | some (a,b) => s!"\n  Lean  {a}\n  Ukehi {b}"
  | none => s!" {ours.length} obligations, Ukehi {theirs.length}"

/-- `decodeAll` with the quick form of `pack`, equal by `packQuickEq`. -/
private def decodeLarge (bytes : List UInt8) : Option Program := do
  let tree ← jsonAt (bytes.length+1) bytes
  guard (Windows.CoreBytes.encode (bytes.length+1) tree = some (packQuick bytes))
  Schema.decode tree

private def read (folder : System.FilePath) (name : String) : IO Program := do
  let bytes := (← IO.FS.readBinFile (folder/(name ++ ".json"))).data.toList
  let some p := if bytes.length < 100000 then Raw.decode bytes else decodeLarge bytes | fail s!"Core {name}"
  return p

def main (args : List String) : IO UInt32 := do
  let [folder] := args | fail "usage: DataGoalVM FOLDER"
  let folder : System.FilePath := folder
  let files := ((← folder.readDir).toList.map (·.fileName)).mergeSort (· ≤ ·)
  let mut bad := 0
  for file in files.filter (·.endsWith ".goals") do
    let name := (file.dropEnd 6).toString
    let p ← read folder name
    let rows := functions (← IO.FS.readFile (folder/file))
    let mut same := 0
    let mut count := 0
    for (i,theirs) in rows do
      let some f := p.fns[i]? | fail s!"{name} function {i}"
      match goals p f with
      | none =>
        bad := bad+1
        IO.println s!"{name} function {i} refused by Lean"
      | some gs =>
        let ours := shown p f gs
        if ours == theirs then
          same := same+1
          count := count+gs.length
        else
          bad := bad+1
          IO.println s!"{name} function {i} differs:{explain ours theirs}"
    IO.println s!"{name}: {rows.length} functions, {same} equal, {count} obligations"
    for (known,q) in [("instance",Example.program),("instance_calls",Example.chain),("instance_loose",Example.loose),
        ("instance_lent",Example.lent),("instance_grown",Example.grown),("instance_stated",Example.stated),("instance_rows",Example.rows)] do
      if name = known then
        if (repr p).pretty != (repr q).pretty then fail s!"another program in {known}"
        IO.println s!"The package of {known} is the decoded one."
  for file in files.filter fun x => x.startsWith "outside_" && x.endsWith ".json" do
    let name := (file.dropEnd 5).toString
    let p ← read folder name
    for f in p.fns do
      if f.name.name = "f" then
        if (goals p f).isSome then
          bad := bad+1
          IO.println s!"{name}: obligations outside the fragment"
        else IO.println s!"{name}: refused by Lean"
  IO.println (if bad = 0 then "Finished." else s!"{bad} differences")
  return if bad = 0 then 0 else 1
