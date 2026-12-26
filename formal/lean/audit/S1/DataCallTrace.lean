import DataCallSafe

/-! Run the static checker beside the Rust validator, and the semantics of
    calls beside the Rust interpreter. A disagreement about acceptance is
    printed, not hidden. A run that contradicts the theorem stops the
    comparison. The rule for arguments is a parameter, with a test of the
    obligation that it leaves. -/
namespace Makoto.S1.Raw.Full.Calls.Trace
open Makoto.S1 NativeProof CoreJson Schema

private def types : List (String × IntTy) :=
  [("U8",.U8),("U16",.U16),("U32",.U32),("U64",.U64),("Usize",.Usize),("I8",.I8),
   ("I16",.I16),("I32",.I32),("I64",.I64),("U128",.U128),("I128",.I128)]

/-- Each box and each vector with storage in the input receives the next free
    name. -/
private def input : J → StateT Nat Option Value
  | .arr [.nat 0] => return unit
  | .arr [.nat 1,.bool b] => return bit b
  | .arr [.nat 2,.str n,.str t] => do return number (← n.toInt?) (← types.lookup t)
  | .arr [.nat 3,.nat i,.arr xs] => return .node (.record i) (← xs.mapM input)
  | .arr [.nat 4,.arr xs] => return .node .array (← xs.mapM input)
  | .arr [.nat 5,x] => do
    let i ← MonadState.get
    set (i+1)
    return boxed i (← input x)
  | .arr [.nat 6] => return .node .none []
  | .arr [.nat 7,x] => return .node .some [← input x]
  | .arr [.nat 8,.nat t,.nat k,.arr xs] => return .node (.variant t k) (← xs.mapM input)
  | .arr [.nat 9,.nat 0,.arr []] => return .node (.vec none 0) []
  | .arr [.nat 9,.nat c,.arr xs] => do
    let i ← MonadState.get
    set (i+1)
    return .node (.vec (some i) c) (← xs.mapM input)
  | _ => failure

private def anonymous : Value → Value
  | .node k xs => .node (match k with | .box _ => .box 0 | .vec i c => .vec (i.map fun _ => 0) c | k => k) (xs.map anonymous)

private def word : Fault → String
  | .bounds => "bounds" | .overflow => "overflow" | .divZero => "div_zero" | .shift => "shift"
  | .variant => "variant" | .unreachable => "unreachable" | .limit => "limit"
  | .invalid => "invalid" | .trapped => "trapped"

private def describe : Calls.Result → String
  | .success out => s!"returned in {out.state.ticks} steps"
  | .rejected why i n => s!"{word why} at {i} in {n} steps"

/-- What the exclusive parameters hold at the end. -/
private def given (out : Good) : List (Option Value) :=
  out.memory.live.back.map fun x => out.memory.live.store.locals[x.1]?

/-- The recorded result, or an explanation. The two limits differ in the
    number of steps. A result comes with the final values of the exclusive
    parameters. -/
private def matched (kind : String) (answer : J) (refs : List J) (ticks steps : Nat) : Calls.Result → Option Bool
  | .success out => do
    let (v,_) ← (input answer).run 0
    let (ws,_) ← (refs.mapM input).run 0
    let ends := given out
    return kind == "return" && same (anonymous v) (anonymous out.value) && out.state.ticks == ticks &&
      ws.length == ends.length && (ws.zip ends).all fun (w,e) => e.any fun e => same (anonymous w) (anonymous e)
  | .rejected .limit _ n => some ((kind == "limit" && n > steps || kind == "depth" && n ≤ steps) && ticks == n)
  | .rejected why i n => match answer with
    | .nat j => some (kind == word why && ticks == n && i == j)
    | _ => some false

private def fail {α : Type} (s : String) : IO α := throw (IO.userError s)

private def file (path : System.FilePath) : IO J := do
  let some (j,[]) := CoreJson.read 100000 (← IO.FS.readFile path).toList | fail s!"JSON {path}"
  return j

private def program (folder : System.FilePath) (name : String) : IO Program := do
  let some p := Raw.decode (← IO.FS.readBinFile (folder/(name ++ ".json"))).data.toList |
    fail s!"Core {name}"
  return p


/-- Functions that call each other. The first is called from outside. -/
private structure Group where
  first : Nat
  depth : Nat
  /-- The refusals of each function beside bare signatures. -/
  parts : List (List String)
  rows : List (List J)
  results : List (String × J × Nat × List J)

abbrev Duty := Program → Func → Store → List Arg → Bool

/-- The same run, but it stops with `trapped` at a call whose obligation does
    not hold. No other run stops like that. -/
private def watched (duty : Duty) (p : Program) (fid : Nat) (args : List Value) (b : Budget) (n : Nat) : Bool :=
  let watch : Engine State Value Fault := {engine with
    perform := fun p f s k => match k with
      | .Call _ (.Fn i) args _ =>
        if (p.fns[i]?).all fun g => duty p g s.live.store args then engine.perform p f s k else .error .trapped
      | _ => engine.perform p f s k}
  if b.depth = 0 then false else
  match p.fns[fid]?,beginAt machine p fid with
  | some f,some c => match prepare p f args with
    | some s => match drive machine watch p f b n c (boot f fid s b) with
      | .rejected .trapped .. => true
      | _ => false
    | none => false
  | _,_ => false

private structure Count where
  returns : Nat := 0
  faults : Nat := 0
  limits : Nat := 0
  invalid : Nat := 0
  unmet : Nat := 0
  internal : Nat := 0

private def plus (a b : Count) : Count :=
  ⟨a.returns+b.returns,a.faults+b.faults,a.limits+b.limits,a.invalid+b.invalid,a.unmet+b.unmet,a.internal+b.internal⟩

private def tell (c : Count) : String :=
  s!"{c.returns} returns {c.faults} faults {c.limits} limits {c.invalid} invalid {c.unmet} unmet"

private def steps : Nat := 3000

/-- Execute every row. Where Rust recorded a result, a well-formed run has to
    match it. A run that is `invalid` here is only counted. The second number
    counts those that no broken obligation explains. An internal error of Rust
    has to be `invalid` here, and is counted if nothing explains it. -/
private def execute (duty : Option Duty) (label : String) (p : Program) (g : Group) : IO (Count × Nat) := do
  let mut n : Count := {}
  let mut bad := 0
  for (row,k) in g.rows.zipIdx do
    let some (args,boxes) := (row.mapM input).run 0 | fail s!"arguments {label}"
    let out := Calls.enter p g.first args ⟨steps,g.depth⟩ 60000
    n := match out with
      | .success _ => {n with returns := n.returns+1}
      | .rejected .limit .. => {n with limits := n.limits+1}
      | .rejected .invalid .. | .rejected .trapped .. => {n with invalid := n.invalid+1}
      | .rejected .. => {n with faults := n.faults+1}
    let broken := match out with
      | .rejected .invalid .. | .rejected .trapped .. => true
      | _ => false
    let unmet := duty.any fun d => watched d p g.first args ⟨steps,g.depth⟩ 60000
    if unmet then n := {n with unmet := n.unmet+1}
    if broken && !unmet then bad := bad+1
    if let .success out := out then
      let ids := (out.memory.acts.flatMap fun a => a.store.retired) ++ out.value.owners ++
        out.memory.live.store.locals.flatMap Value.owners
      unless (out.memory.live.views.all fun k => match out.memory.live.store.locals[k]?,args[k]? with
        | some x,some y => same x y
        | _,_ => false) do fail s!"{label}: changed shared argument"
      unless ids.length == boxes && ids.Nodup && ids.all (· < boxes) do fail s!"{label}: lost or repeated box"
    if !g.results.isEmpty then
      let some (kind,answer,ticks,refs) := g.results[k]? | fail s!"missing result {label}"
      if kind == "internal" then
        if !unmet then n := {n with internal := n.internal+1}
        unless broken do fail s!"{label} row {k}: Rust internal error, Lean {describe out}"
      else unless broken || matched kind answer refs ticks steps out == some true do
        fail s!"{label} row {k}: Rust {kind} in {ticks} steps, Lean {describe out}"
  return (n,bad)

private def text : J → Option String
  | .str s => some s
  | _ => none

private def group : J → Option Group
  | .arr [.nat first,.nat depth,.arr parts,.arr rows,.arr seen] => do
    let parts ← parts.mapM fun | .arr xs => xs.mapM text | _ => none
    let rows ← rows.mapM fun | .arr xs => some xs | _ => none
    let results := seen.filterMap fun
      | .arr [.str kind,answer,.nat n] => some (kind,answer,n,[])
      | .arr [.str kind,answer,.nat n,.arr refs] => some (kind,answer,n,refs)
      | _ => none
    return ⟨first,depth,parts,rows,results⟩
  | _ => none

/-- The groups of one file. Verdicts are compared per function. -/
private def batch (rule : Rule) (duty : Option Duty) (folder : System.FilePath) (name : String) (run : Bool) : IO Unit := do
  let p ← program folder name
  let .arr all ← file (folder/(name ++ ".seen")) | fail name
  let good := name.endsWith ".accepted"
  let mut (total,functions,yes) := (({} : Count),0,0)
  for x in all do
    let some g := group x | fail s!"row {name}"
    let label := s!"{name} group {g.first}"
    let mut every := true
    for (codes,k) in g.parts.zipIdx do
      let some f := p.fns[g.first+k]? | fail s!"function {label}"
      let ok := Calls.function rule p f
      functions := functions+1
      if ok then yes := yes+1
      every := every && ok
      if ok != codes.isEmpty then
        IO.println s!"{name} function {g.first+k} accepted by {if ok then "Lean" else "Rust"} only: {" ".intercalate codes}"
    let (n,bad) ← if run then execute duty label p g else pure ({},0)
    if every && bad != 0 then fail s!"{label}: accepted by the checker, but {tell n}"
    if good && (bad != 0 || n.internal != 0) then IO.println s!"{label} accepted by Rust: {tell n} {n.internal} internal"
    total := plus total n
  IO.println s!"{name}: {all.length} groups, {functions} functions, {yes} accepted by Lean, {tell total}"

/-- `verdicts` as the first argument skips the runs. -/
private def every (rule : Rule) (duty : Option Duty) (args : List String) : IO Unit := do
  let (run,args) := match args with
    | "verdicts" :: r => (false,r)
    | r => (true,r)
  for folder in args do
    let folder := System.FilePath.mk folder
    let files := (← folder.readDir).toList.map (·.fileName)
    for name in (files.filterMap fun f => if f.endsWith ".seen" then some (f.dropEnd 5).toString else none).mergeSort do
      batch rule duty folder name run
  IO.println "Finished."

/-- The byte reader recurses once per byte, so it needs the large stack of a
    dedicated thread. -/
def compare (rule : Rule) (duty : Option Duty) (args : List String) : IO Unit := do
  IO.ofExcept (← IO.wait (← IO.asTask (every rule duty args) .dedicated))

end Makoto.S1.Raw.Full.Calls.Trace
