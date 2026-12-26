import DataStaticRun

/-! Run the static checker beside the Rust validator, and the Core semantics
    beside the Rust interpreter. A disagreement about acceptance is printed,
    not hidden. A run that contradicts the theorem stops the comparison. -/
open Makoto.S1 NativeProof CoreJson Schema Raw Full

private def types : List (String × IntTy) :=
  [("U8",.U8),("U16",.U16),("U32",.U32),("U64",.U64),("Usize",.Usize),("I8",.I8),
   ("I16",.I16),("I32",.I32),("I64",.I64),("U128",.U128),("I128",.I128)]

/-- Each box in the input receives the next free name. -/
private def input : J → StateT Nat Option Value
  | .arr [.nat 0] => return unit
  | .arr [.nat 1,.bool b] => return bit b
  | .arr [.nat 2,.str n,.str t] => do return number (← n.toInt?) (← types.lookup t)
  | .arr [.nat 3,.nat i,.arr xs] => return .node (.record i) (← xs.mapM input)
  | .arr [.nat 4,.arr xs] => return .node .array (← xs.mapM input)
  | .arr [.nat 5,x] => do
    let i ← get
    set (i+1)
    return boxed i (← input x)
  | .arr [.nat 6] => return .node .none []
  | .arr [.nat 7,x] => return .node .some [← input x]
  | .arr [.nat 8,.nat t,.nat k,.arr xs] => return .node (.variant t k) (← xs.mapM input)
  | _ => failure

private def anonymous : Value → Value
  | .node k xs => .node (match k with | .box _ => .box 0 | k => k) (xs.map anonymous)

private def word : Fault → String
  | .bounds => "bounds" | .overflow => "overflow" | .divZero => "div_zero" | .shift => "shift"
  | .variant => "variant" | .unreachable => "unreachable" | .limit => "limit"
  | .invalid => "invalid" | .trapped => "trapped"

private def describe : Outcome Window Store Value Fault → String
  | .success out => s!"returned in {out.state.ticks} steps"
  | .rejected why i n => s!"{word why} at {i} in {n} steps"

/-- The recorded result, or an explanation. -/
private def matched (kind : String) (answer : J) (ticks : Nat) :
    Outcome Window Store Value Fault → Option Bool
  | .success out => do
    let (v,_) ← (input answer).run 0
    return kind == "return" && same (anonymous v) (anonymous out.value) && out.state.ticks == ticks
  | .rejected why i n => match answer with
    | .nat j => some (kind == word why && ticks == n && (kind == "limit" || i == j))
    | _ => some false

private def fail {α : Type} (s : String) : IO α := throw (IO.userError s)

private def file (path : System.FilePath) : IO J := do
  let some (j,[]) := CoreJson.read 100000 (← IO.FS.readFile path).toList | fail s!"JSON {path}"
  return j

private def program (folder : System.FilePath) (name : String) : IO Program := do
  let some p := Raw.decode (← IO.FS.readBinFile (folder/(name ++ ".json"))).data.toList |
    fail s!"Core {name}"
  return p


/-- One function: its input rows, and for each row the recorded result. -/
private structure Case where
  fid : Nat
  steps : Nat
  rows : List (List J)
  results : List (String × J × Nat)

private structure Count where
  returns : Nat := 0
  faults : Nat := 0
  limits : Nat := 0
  invalid : Nat := 0
  internal : Nat := 0

private def plus (a b : Count) : Count :=
  ⟨a.returns+b.returns,a.faults+b.faults,a.limits+b.limits,a.invalid+b.invalid,a.internal+b.internal⟩

private def tell (c : Count) : String :=
  s!"{c.returns} returns {c.faults} faults {c.limits} limits {c.invalid} invalid"

private def codesOf (xs : List J) : String :=
  " ".intercalate (xs.filterMap fun | .str s => some s | _ => none)

/-- Execute every row. Where Rust recorded a result, a well-formed run has to
    match it. A run that is `invalid` here is only counted. -/
private def execute (label : String) (p : Program) (c : Case) (recorded : Bool) : IO Count := do
  let mut n : Count := {}
  for (row,k) in c.rows.zipIdx do
    let some (args,boxes) := (row.mapM input).run 0 | fail s!"arguments {label}"
    let out := enter p c.fid args ⟨c.steps,128⟩ 60000
    n := match out with
      | .success _ => {n with returns := n.returns+1}
      | .rejected .limit .. => {n with limits := n.limits+1}
      | .rejected .invalid .. | .rejected .trapped .. => {n with invalid := n.invalid+1}
      | .rejected .. => {n with faults := n.faults+1}
    if let .success out := out then
      let ids := out.memory.retired ++ out.value.owners
      unless ids.length == boxes && ids.Nodup && ids.all (· < boxes) do fail s!"{label}: lost or repeated box"
    if recorded then
      let some (kind,answer,ticks) := c.results[k]? | fail s!"missing result {label}"
      let broken := match out with
        | .rejected .invalid .. | .rejected .trapped .. => true
        | _ => false
      if kind == "internal" then
        n := {n with internal := n.internal+1}
        unless broken do fail s!"{label} row {k}: Rust internal error, Lean {describe out}"
      else unless broken || matched kind answer ticks out == some true do
        fail s!"{label} row {k}: Rust {kind} in {ticks} steps, Lean {describe out}"
  return n

/-- The rule that refuses a statement, as far as the comparison needs it. -/
private def objection (p : Program) (f : Func) (st : Static.St) (k : StmtKind) : String :=
  let q? := match k with
    | .Let _ (.Load q) | .Assign q _ | .Drop q => some q
    | _ => none
  match q? with
  | none => "another rule"
  | some q =>
    let shape := do Static.follow p (fun _ _ _ => true) [] (← f.locals[q.localId]?).ty q.proj
    if (Static.place p f st q).isNone && shape.isSome then "no variant check in force"
    else if !st.reaches q then "a part that may have been dropped" else "another rule"

/-- The objection to the first refused statement, inside nested blocks. The
    number bounds the steps. -/
private def blame (p : Program) (f : Func) : Nat → List Stmt → Static.St → String
  | 0,_,_ => "a body with too many steps"
  | _,[],_ => "another rule"
  | n+1,x::xs,st => match Static.stmt p f x st with
    | some o => match o.next with
      | some u => blame p f n xs u
      | none => "another rule"
    | none =>
      let first := fun (tries : List (List Stmt × Static.St)) =>
        match tries.find? fun (code,u) => (Static.block p f code u).isNone with
        | some (code,u) => blame p f n code u
        | none => "another rule"
      match x.kind with
      | .If c yes no => match Static.operand p f st c with
        | some (_,u) => first [(yes,u),(no,u)]
        | none => "another rule"
      | .Switch o as => match Static.operand p f st o with
        | some (t,u) =>
          let moved := match o with | .Move _ => true | _ => false
          first (as.filterMap fun a => (Static.arrive p f moved t u a.pattern).map (a.body,·))
        | none => "another rule"
      | .While head c _ _ body _ => match Static.block p f head st with
        | some ⟨some a,_⟩ => match Static.operand p f a c with
          | some (_,u) => first [(body,u)]
          | none => "another rule"
        | _ => blame p f n head st
      | k => objection p f st k

private def refusal (p : Program) (f : Func) : String :=
  if !(f.locals.all fun l => Static.bounded p 64 l.ty) then "a type deeper than 64"
  else blame p f 100000 (f.body.getD []) (Static.begin f)

/-- The static verdict and the runs of one function. Without its rows only
    the verdict counts. -/
private def examine (label : String) (p : Program) (c : Case) (rust : Option String) : IO (Bool × Count) := do
  let some f := p.fns[c.fid]? | fail s!"function {label}"
  let yes := Static.function p f
  let n ← execute label p c (rust.isNone && !c.rows.isEmpty)
  if yes && n.invalid != 0 then fail s!"{label}: accepted by the checker, but {tell n}"
  match rust,yes with
  | none,false => IO.println s!"{label} accepted by Rust only ({refusal p f}), {tell n} {n.internal} internal"
  | some codes,true => IO.println s!"{label} accepted by Lean only, {tell n}, Rust {codes}"
  | none,true => if n.invalid != 0 || n.internal != 0 then fail s!"{label}: ill-formed run"
  | _,_ => pure ()
  return (yes,n)

private def summary (name side : String) (xs : List (Bool × Count)) : IO Unit := do
  let yes := (xs.filter (·.1)).length
  let n := xs.foldl (fun n x => plus n x.2) {}
  IO.println s!"{name} {side} by Rust: {xs.length} functions, {yes} accepted by Lean, {tell n}"

/-- A batch of generated functions with common input rows. -/
private def batch (folder : System.FilePath) (name : String) (run : Bool) : IO Unit := do
  let p ← program folder name
  let .arr [.arr rows,.arr all] ← file (folder/(name ++ ".seen")) | fail name
  let rows := if run then rows.filterMap fun | .arr r => some r | _ => none else []
  let good := name.endsWith ".accepted"
  let mut done := []
  for x in all do
    let .arr [.nat fid,.arr seen] := x | fail s!"row {name}"
    let results := seen.filterMap fun | .arr [.str kind,answer,.nat n] => some (kind,answer,n) | _ => none
    let c : Case := ⟨fid,5000,rows,results⟩
    done := (← examine s!"{name} function {fid}" p c (if good then none else some (codesOf seen))) :: done
  if good && Static.accepts p != done.all (·.1) then fail s!"{name}: different verdict for the program"
  summary name (if good then "accepted" else "refused") done

/-- A program of the earlier comparison. -/
private def earlier (folder : System.FilePath) (name : String) (good : Bool) : IO Unit := do
  if good then
    let p ← program folder name
    let .arr groups ← file (folder/(name ++ ".runs")) | fail name
    let mut done := []
    for g in groups do
      let .arr [.nat fid,.nat steps,.arr rows] := g | fail s!"group {name}"
      let rows := rows.filterMap fun
        | .arr [.arr xs,.str kind,answer,.nat n,.arr []] => some (xs,kind,answer,n) | _ => none
      let c : Case := ⟨fid,steps,rows.map (·.1),rows.map (·.2)⟩
      done := (← examine s!"{name} function {fid}" p c none) :: done
    if Static.accepts p != done.all (·.1) then fail s!"{name}: different verdict for the program"
    summary name "accepted" done
  else
    let .arr [.arr codes,.arr groups] ← file (folder/(name ++ ".refused")) | fail name
    let some p := Raw.decode (← IO.FS.readBinFile (folder/(name ++ ".json"))).data.toList |
      IO.println s!"{name} refused by Rust: unreadable for Lean"
    let mut done := []
    for g in groups do
      let .arr [.nat fid,.arr rows] := g | fail s!"group {name}"
      let rows := rows.filterMap fun | .arr xs => some xs | _ => none
      done := (← examine s!"{name} function {fid}" p ⟨fid,5000,rows,[]⟩ (some (codesOf codes))) :: done
    summary name "refused" done

/-- `verdicts` as the first argument skips the runs of generated functions. -/
private def every (args : List String) : IO Unit := do
  let (run,args) := match args with
    | "verdicts" :: r => (false,r)
    | r => (true,r)
  for folder in args do
    let folder := System.FilePath.mk folder
    let files := (← folder.readDir).toList.map (·.fileName)
    let names (ext : String) := (files.filterMap fun f =>
      if f.endsWith ext then some (f.dropEnd ext.length).toString else none).mergeSort
    for name in names ".runs" do earlier folder name true
    for name in names ".refused" do earlier folder name false
    for name in names ".seen" do batch folder name run
  IO.println "Finished."

/-- The byte reader recurses once per byte, so it needs the large stack of a
    dedicated thread. -/
def main (args : List String) : IO Unit := do
  IO.ofExcept (← IO.wait (← IO.asTask (every args) .dedicated))
