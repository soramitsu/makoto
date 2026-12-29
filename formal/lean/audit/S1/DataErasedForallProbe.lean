import DataErasedForallVerify
import ErasedPrinter
open Makoto.S1 Schema Raw Full Goal Erased.Interleaved
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def keep (i : Nat) := [5,6].contains i

private def observed (s : Calls.State) :=
  (s.live.fid,s.live.store.locals,s.live.store.retired,s.saved.map (·.fid),s.room)

private def run (p : Schema.Program) (i ticks depth : Nat) (x : UInt32) : IO Unit := do
  let work := if x == 0 then ticks else ticks+1
  let b : Budget := ⟨ticks,depth⟩
  let args := Erased.argument x
  let q := Table.table p
  let .success a := Calls.enter p i args b work | failed "original"
  let .success d := Calls.enter q i args b work | failed "projection"
  unless a.value == bit true && d.value == a.value && a.state.ticks == ticks &&
      d.state.ticks == ticks && a.history.length == work &&
      a.history.map observed == d.history.map observed &&
      (a.history.map (·.saved.length)).max?.getD 0 + 1 == depth do failed "execution"
  for (budget,n) in [(⟨ticks-1,depth⟩,work),(b,work-1),(⟨ticks,depth-1⟩,work)] do
    let .rejected .limit site tick := Calls.enter p i args budget n | failed "limit"
    let .rejected .limit site' tick' := Calls.enter q i args budget n | failed "projection limit"
    unless site == site' && tick == tick' do failed "changed limit"

private def rejected (p : Schema.Program) (i : Nat) (f : Func) (changes : List Block) : IO Unit := do
  for changed in changes do
    let q := { p with fns := p.fns.set i {f with body := some changed} }
    let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode q) | failed "encode"
    let bytes := (List.range n).map fun j => (w >>> (8*j)).toUInt8
    let some decoded := Erased.read bytes | failed "invalid edit"
    if (Erased.Universal.verify bytes keep id 64 6 .U32).isSome then failed "bad closure accepted"
    let .success out := Calls.enter decoded 6 (Erased.argument 1) ⟨16,2⟩ 17 | failed "edited execution"
    unless out.value == bit true do failed "proof affected result"

private def snapshots (p : Schema.Program) : IO Unit := do
  let some f := p.fns[6]? | failed "relay"
  let some code := f.body | failed "relay body"
  let some x := code[3]? | failed "snapshot site"
  let .Ghost (.Let dst v) := x.kind | failed "snapshot"
  let .View inner := v.kind | failed "array view"
  let some init := code[2]? | failed "initialization"
  let change := fun (t : Ty) =>
    code.set 3 { x with kind := .Ghost (.Let dst {v with kind := .View {inner with ty := t}}) }
  let before := (code.set 2 x).set 3 init
  let after := code.take 3 ++ (code.drop 4).take 2 ++ [x] ++ code.drop 6
  let some gs := Erased.goals p {f with body := some after} 64 | failed "moved snapshot"
  if gs.all Erased.Universal.admits then failed "lost overwrite"
  rejected p 6 f [before,after,change (.Array (.Int .U32) 3),change (.Array (.Int .U8) 2),
    code.set 3 {x with kind := .Ghost (.Let 3 v)},code.set 7 x]

private def edits (p : Schema.Program) : IO Unit := do
  let some f := p.fns[5]? | failed "tested"
  let some code := f.body | failed "body"
  let some x := code[1]? | failed "range"
  let .Ghost (.AssertForall bs _ a [inside]) := x.kind | failed "local assertion"
  let some y := code[2]? | failed "nested"
  let .Ghost (.AssertForall [i,j] _ b proof) := y.kind | failed "dependent range"
  let some z := code[4]? | failed "guard"
  let .Ghost (.AssertForall ts (some c) d steps) := z.kind | failed "source guard"
  let bad := { a with kind := .Bool false }
  let edit := fun (n : Nat) (stmt : Stmt) (k : GhostKind) =>
    code.set n { stmt with kind := .Ghost k }
  let changes := [
    edit 1 x (.AssertForall [] none a [inside]),
    edit 1 x (.AssertForall bs none bad [inside]),
    edit 1 x (.AssertForall bs none a [{ inside with kind := .Assert bad .Auto }]),
    edit 1 x (.AssertForall bs none a [{ inside with kind := .Assume a }]),
    edit 2 y (.AssertForall [j,i] none b proof),
    edit 4 z (.AssertForall ts none d steps),
    edit 4 z (.AssertForall ts (some c) bad steps)]
  rejected p 5 f changes

private def fixture (bs : List UInt8) : IO Unit := do
  let some (p,rows) := Table.generate bs keep id 64 | failed "generate"
  unless Erased.Universal.complete rows && !Table.validRows rows do failed "question checker"
  let mut missing := 0
  let mut reads := 0
  for (i,count,ticks,depth) in [(5,9,7,1),(6,4,16,2)] do
    let some f := p.fns[i]? | failed "function"
    let some gs := rows.lookup i | failed "questions"
    unless gs.length == count && (Erased.Universal.verify bs keep id 64 i .U32).isSome do
      failed "verification"
    IO.println s!"function {i}"
    for row in erasedRows p f gs do IO.println row
    for g in gs do
      if Erased.Universal.admits { g with claim := .prop false } then failed "false claim"
      if Erased.Snapshot.reads g then
        reads := reads+1
        let .bin .eq (.get _ a idx) _ := g.claim | failed "read claim"
        let noRange := g.hyps.filter fun t => decide (t ≠ Erased.Snapshot.bounds a idx)
        let noFill := g.hyps.filter fun t => (Erased.Snapshot.sizeOfFill t).isNone
        for hyps in [noRange,noFill] do
          if Erased.Universal.admits { g with hyps } then failed "unjustified read"
      if !Erased.Universal.admits { g with hyps := [] } then missing := missing+1
    for x in ([0,1,255,256,4294967295] : List UInt32) do run p i ticks depth x
  unless reads == 1 && missing == 10 do failed s!"missing hypotheses {missing}"
  edits p
  snapshots p

private def prost (bs : List UInt8) : IO Unit := do
  let some p := Erased.read bs | failed "proST"
  for (i,count) in [(21,19),(47,25)] do
    let some f := p.fns[i]? | failed "function"
    let some gs := Erased.goals p f 64 | failed s!"proST {i}"
    let original := gs.filter fun g => decide (g.cls ≠ .lemmaLaw)
    unless original.length == count && gs.length == count+3 && (Goal.goals p f).isNone do
      failed "proST goals"
    IO.println s!"function {i}"
    for row in erasedRows p f original do IO.println row

private def treeEdit (q : Schema.Program) (ticks : Nat := 5) : IO Unit := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode q) | failed "nested encode"
  let bytes := (List.range n).map fun j => (w >>> (8*j)).toUInt8
  let some decoded := Erased.read bytes | failed "nested decode"
  if (Erased.Universal.verify bytes (· == 5) id 64 5 .U32).isSome then failed "bad tree"
  run decoded 5 ticks 1 17

private def treeChanges (p : Schema.Program) (f : Func) : IO Unit := do
  let some code := f.body | failed "tree body"
  let some x := code[1]? | failed "range tree"
  let .Ghost (.AssertForall [j,k] none a [root]) := x.kind | failed "dependent binders"
  let .If test [first] [other] := root.kind | failed "outer branch"
  let .AssertBy aim [child] := first.kind | failed "local proof"
  let .LemmaCall i args := child.kind | failed "nested lemma"
  let some y := code[2]? | failed "guarded tree"
  let .Ghost (.AssertForall bs (some guard) b [step]) := y.kind | failed "guarded binder"
  let .If criterion onYes onNo := step.kind | failed "inner branch"
  let set := fun (n : Nat) (stmt : Stmt) (kind : GhostKind) =>
    let edited := code.set n {stmt with kind := .Ghost kind}
    {p with fns := p.fns.set 5 {f with body := some edited}}
  let left := fun (target : Spec) (task : GhostKind) =>
    let proof := {first with kind := .AssertBy target [{child with kind := task}]}
    set 1 x (.AssertForall [j,k] none a [{root with kind := .If test [proof] [other]}])
  let branch := fun (test : Spec) => {step with kind := .If test onYes onNo}
  let falsehood := {a with kind := .Bool false}
  for bad in [left falsehood child.kind,left aim (.Assume aim),left aim (.LemmaCall i []),
      left aim (.LemmaCall i args.reverse),set 1 x (.AssertForall [k,j] none a [root]),
      set 2 y (.AssertForall bs none b [step]),
      set 2 y (.AssertForall bs (some guard) b [branch {criterion with kind := .Bool true}]),
      set 2 y (.AssertForall bs (some guard) b [{step with kind := .If criterion onNo onYes}])] do
    treeEdit bad
  let some law := p.lemmas[i]? | failed "lemma"
  let some conclusion := law.ensures.head? | failed "conclusion"
  for bad in [{law with body := none},
      {law with ensures := [{conclusion with prop := falsehood}]}] do
    treeEdit {p with lemmas := p.lemmas.set i bad}

private def tree (bs : List UInt8) : IO Unit := do
  let some (p,f,_) := Erased.Universal.verify bs (· == 5) id 64 5 .U32 | failed "tree verification"
  let some gs := Erased.goals p f 64 | failed "tree goals"
  let raw := gs.filter fun g => decide (g.cls ≠ .lemmaLaw)
  unless raw.length == 13 && gs.length == 16 do failed "tree row count"
  IO.println "function 5"
  for row in erasedRows p f raw do IO.println row
  let mut stripped := 0
  for g in gs do
    if Erased.Universal.admits {g with claim := .prop false} then failed "false tree claim"
    if !Erased.Universal.admits {g with hyps := []} then stripped := stripped + 1
  unless stripped == 14 do failed "tree premise count"
  for x in [0,1,2,128,4294967295] do run p 5 5 1 x
  treeChanges p f

private def matchChanges (p : Schema.Program) (f : Func) : IO Unit := do
  let some code := f.body | failed "match body"
  let some x := code[3]? | failed "integer match"
  let .Ghost (.Match num [a,b,other]) := x.kind | failed "integer arms"
  let [one] := a.steps | failed "first arm"
  let .Assert prop _ := one.kind | failed "first assertion"
  let some y := code[5]? | failed "option match"
  let .Ghost (.Match opt [hit,miss]) := y.kind | failed "option arms"
  let some z := code[6]? | failed "enum match"
  let .Ghost (.Match tag [first,wild]) := z.kind | failed "enum arms"
  let set := fun (i : Nat) (stmt : Stmt) (s : Spec) (arms : List GhostArm) =>
    let edited := code.set i {stmt with kind := .Ghost (.Match s arms)}
    {p with fns := p.fns.set 5 {f with body := some edited}}
  let changed := fun (value : SpecPattern) => set 3 x num [{a with pattern := value},b,other]
  let named : Binder := ⟨0,"value",.Int .U32,none⟩
  for bad in [set 3 x num [],set 3 x num [a,b],set 3 x num [other,b,other],
      changed .None,changed (.Int "2"),changed (.Bool true),
      set 3 x num [{a with steps := b.steps},b,other],
      set 3 x num [{a with steps := [{one with kind := .Assume prop}]},b,other],
      set 5 y opt [{hit with pattern := .Some (some named)},miss],
      set 6 z tag [{first with pattern := .Variant 9},wild],
      set 6 z tag [{first with pattern := .Bind 0 [none]},wild]] do
    treeEdit bad 9

private def choices (bs : List UInt8) : IO Unit := do
  let some (p,f,_) := Erased.Universal.verify bs (· == 5) id 64 5 .U32 | failed "match verification"
  let some gs := Erased.goals p f 64 | failed "match goals"
  unless gs.length == 14 do failed "match count"
  IO.println "function 5"
  for row in erasedRows p f gs do IO.println row
  let mut stripped := 0
  for g in gs do
    if Erased.Universal.admits {g with claim := .prop false} then failed "false match claim"
    if !Erased.Universal.admits {g with hyps := []} then stripped := stripped + 1
  unless stripped == 12 do failed "match premise count"
  for x in [0,1,2,128,4294967295] do run p 5 9 1 x
  matchChanges p f

private def localChanges (p : Schema.Program) (f : Func) : IO Unit := do
  let some code := f.body | failed "local body"
  let some point := code[3]? | failed "local proof"
  let .Ghost (.AssertBy prop [a,b,u,v]) := point.kind | failed "proof statements"
  let .Let dst term := a.kind | failed "local binding"
  let .View src := term.kind | failed "local view"
  let .AssertForall range guard body steps := u.kind | failed "local assertion"
  let edit := fun (items : List GhostStmt) =>
    code.set 3 {point with kind := .Ghost (.AssertBy prop items)}
  let first := fun (j : Nat) (t : Spec) => edit [{a with kind := .Let j t},b,u,v]
  let wrong := {term with kind := .View {src with ty := .Array (.Int .U32) 3}}
  let falsehood := {body with kind := .Bool false}
  let leaked := code.set 5 {point with kind := .Ghost u.kind}
  for change in [edit [b,u,v],edit [a,u,v],edit [a,b,a,u,v],edit [a,u,v,b],first 0 term,
      first 5 term,first dst wrong,first dst {term with ty := .Seq (.Int .U8)},
      edit [a,b,{u with kind := .AssertForall range guard falsehood steps},v],leaked] do
    treeEdit {p with fns := p.fns.set 5 {f with body := some change}} 8

private def localProofs (bs : List UInt8) : IO Unit := do
  let some (p,f,_) := Erased.Universal.verify bs (· == 5) id 64 5 .U32 | failed "locals verification"
  let some gs := Erased.goals p f 64 | failed "local goals"
  unless gs.map (·.binders.length) == [6,7,7,7,7,5,6,6,4,4,4,4] do failed "local scopes"
  IO.println "function 5"
  for row in erasedRows p f gs do IO.println row
  let mut stripped := 0
  for g in gs do
    if Erased.Universal.admits {g with claim := .prop false} then failed "false local claim"
    if !Erased.Universal.admits {g with hyps := []} then stripped := stripped + 1
  unless stripped == 10 do failed "local premise count"
  for x in [0,1,2,128,4294967295] do
    run p 5 8 1 x
    let .success out := Calls.enter p 5 (Erased.argument x) ⟨8,1⟩ 9 | failed "local run"
    for step in out.history do
      for i in [4,5,6] do
        unless step.live.store.locals[i]? == some empty do failed "ghost slot changed"
  localChanges p f

private def deepChanges (p : Schema.Program) (f : Func) : IO Unit := do
  let some code := f.body | failed "deep body"
  let some x := code[1]? | failed "outer assertion"
  let .Ghost (.AssertForall [i] none a [mid]) := x.kind | failed "outer universal"
  let .AssertForall [j] none b [branch] := mid.kind | failed "middle universal"
  let .If c [last] other := branch.kind | failed "deep branch"
  let .AssertForall [k] (some guard) d [y,z] := last.kind | failed "inner universal"
  let wrap := fun (bs : List Binder) (claim : Spec) (inside : GhostStmt) =>
    let root := {x with kind := .Ghost (.AssertForall bs none claim [inside])}
    {p with fns := p.fns.set 5 {f with body := some (code.set 1 root)}}
  let middle := fun (bs : List Binder) (claim : Spec) (inside : GhostStmt) =>
    wrap [i] a {mid with kind := .AssertForall bs none claim [inside]}
  let inner := fun (bs : List Binder) (test : Option Spec) (claim : Spec) (steps : List GhostStmt) =>
    let u := {last with kind := .AssertForall bs test claim steps}
    middle [j] b {branch with kind := .If c [u] other}
  let no := {a with kind := .Bool false}
  for change in [wrap [] a mid,wrap [i] no mid,middle [] b branch,middle [j] no branch,
      inner [] (some guard) d [y,z],inner [k] none d [y,z],inner [k] (some guard) no [y,z],
      inner [k] (some guard) d [y,{z with kind := .Assume d}],
      wrap [i] a last,middle [j] b {branch with kind := .If c [z] other}] do
    treeEdit change 4

private def deeper (bs : List UInt8) : IO Unit := do
  let some (p,f,_) := Erased.Universal.verify bs (· == 5) id 64 5 .U32 | failed "deep verification"
  let some gs := Erased.goals p f 64 | failed "deep goals"
  unless gs.map (·.binders.length) == [3,4,5,5,5,4,2,2] do failed "deep scopes"
  IO.println "function 5"
  for row in erasedRows p f gs do IO.println row
  let mut stripped := 0
  for g in gs do
    if Erased.Universal.admits {g with claim := .prop false} then failed "false deep claim"
    if !Erased.Universal.admits {g with hyps := []} then stripped := stripped + 1
  unless stripped == 6 do failed "deep premise count"
  for x in [0,1,2,128,4294967295] do run p 5 4 1 x
  deepChanges p f

private def finiteChanges (p : Schema.Program) (f : Func) : IO Unit := do
  let some code := f.body | failed "finite body"
  let some x := code[3]? | failed "Boolean match"
  let .Ghost (.Match flag [no,yes]) := x.kind | failed "Boolean arms"
  let some y := code[4]? | failed "option match"
  let .Ghost (.Match item [miss,hit]) := y.kind | failed "option arms"
  let some z := code[5]? | failed "enum match"
  let .Ghost (.Match color [a,b,c]) := z.kind | failed "enum arms"
  let set := fun (i : Nat) (stmt : Stmt) (s : Spec) (arms : List GhostArm) =>
    let edited := code.set i {stmt with kind := .Ghost (.Match s arms)}
    {p with fns := p.fns.set 5 {f with body := some edited}}
  for bad in [set 3 x flag [yes],set 3 x flag [no],set 3 x flag [yes,yes],
      set 3 x flag [{no with steps := yes.steps},yes],set 3 x flag [no,{yes with steps := no.steps}],
      set 3 x {flag with ty := .Int .U32} [no,yes],
      set 4 y item [hit],set 4 y item [miss],set 4 y item [hit,hit],
      set 4 y {item with kind := flag.kind} [miss,hit],
      set 5 z color [a,b],set 5 z color [b,c],set 5 z color [a,c],
      set 5 z color [a,b,b]] do
    treeEdit bad 8

private def exhaustive (bs : List UInt8) : IO Unit := do
  let some (p,f,_) := Erased.Universal.verify bs (· == 5) id 64 5 .U32 | failed "finite verification"
  let some gs := Erased.goals p f 64 | failed "finite goals"
  unless gs.length == 9 do failed "finite count"
  IO.println "function 5"
  for row in erasedRows p f gs do IO.println row
  let mut stripped := 0
  for g in gs do
    if Erased.Universal.admits {g with claim := .prop false} then failed "false finite claim"
    if !Erased.Universal.admits {g with hyps := []} then stripped := stripped + 1
  unless stripped == 7 do failed "finite premise count"
  for x in [0,1,2,128,4294967295] do run p 5 8 1 x
  finiteChanges p f

private def namedChanges (p : Schema.Program) (f : Func) : IO Unit := do
  let some code := f.body | failed "named body"
  let some x := code[4]? | failed "named match"
  let .Ghost (.AssertBy prop [snap,choice]) := x.kind | failed "named proof"
  let .Match a [someArm,noneArm] := choice.kind | failed "option arms"
  let .Some (some b) := someArm.pattern | failed "payload name"
  let [equation,bound,all] := someArm.steps | failed "payload facts"
  let .Assert relation hint := equation.kind | failed "payload assertion"
  let some y := code[5]? | failed "second match"
  let .Ghost (.AssertBy prop' [choice']) := y.kind | failed "second proof"
  let .Match a' [_,wild] := choice'.kind | failed "wildcard"
  let set := fun (s : Spec) (xs : List GhostArm) =>
    let proof := [snap,{choice with kind := .Match s xs}]
    code.set 4 {x with kind := .Ghost (.AssertBy prop proof)}
  let binding := fun (binder : Binder) =>
    set a [{someArm with pattern := .Some (some binder)},noneArm]
  let wrong := {equation with kind := .Assert {relation with kind := .Bool false} hint}
  let edit := fun (steps : List GhostStmt) => set a [{someArm with steps},noneArm]
  let leaked := code.set 5 {y with kind := .Ghost (.AssertBy prop' [choice',bound])}
  let missing := code.set 4 {x with kind := .Ghost (.AssertBy prop [choice])}
  for changed in [binding {b with id := 600},binding {b with ty := .Int .U8},
      binding {b with range := some (relation,relation)},set {a with ty := .Option .Bool} [someArm,noneArm],
      set a [someArm],set a [someArm,someArm],set a [noneArm,someArm],
      set a [{someArm with pattern := .Some none},noneArm],
      set a [someArm,{noneArm with steps := [bound]}],set a' [{someArm with steps := [wrong]},wild],
      edit [wrong,bound,all],edit [equation,{bound with kind := .Assume relation},all],
      leaked,missing] do
    treeEdit {p with fns := p.fns.set 5 {f with body := some changed}} 8

private def names (bs : List UInt8) : IO Unit := do
  let some (p,f,_) := Erased.Universal.verify bs (· == 5) id 64 5 .U32 | failed "named verification"
  let some gs := Erased.goals p f 64 | failed "named goals"
  unless gs.map (·.binders.length) == [7,7,7,8,8,6,6,6,5,5,5] do failed "named scopes"
  IO.println "function 5"
  for row in erasedRows p f gs do IO.println row
  let mut stripped := 0
  for g in gs do
    if Erased.Universal.admits {g with claim := .prop false} then failed "false named claim"
    if !Erased.Universal.admits {g with hyps := []} then stripped := stripped + 1
  unless stripped == 9 do failed "named premise count"
  for x in [0,1,2,128,4294967295] do run p 5 8 1 x
  namedChanges p f

private def orderChanges (p : Schema.Program) (f : Func) : IO Unit := do
  let some code := f.body | failed "mixed proof body"
  let some x := code[4]? | failed "mixed proof"
  let .Ghost (.AssertBy aim [step,a,u,test,b,v,last]) := x.kind | failed "mixed steps"
  let .Let dst _ := a.kind | failed "first binding"
  let .Let otherSlot value := b.kind | failed "sepredicate binding"
  let .If predicate [one] other := test.kind | failed "inner branch"
  let .Assert _ hint := one.kind | failed "branch assertion"
  let .AssertForall binders guard prop sub := v.kind | failed "sepredicate read"
  let no := {aim with kind := .Bool false}
  let branch := {test with kind := .If predicate [{one with kind := .Assert no hint}] other}
  let wrongType := {b with kind := .Let otherSlot {value with ty := .Seq (.Int .U8)}}
  let repeated := {b with kind := .Let dst value}
  let wrong := {v with kind := .AssertForall binders guard {prop with kind := .Bool false} sub}
  let change := fun (steps : List GhostStmt) => code.set 4 {x with kind := .Ghost (.AssertBy aim steps)}
  for bad in [change [step,u,a,test,b,v,last],change [step,a,u,test,v,b,last],
      change [step,a,u,test,repeated,v,last],change [step,a,u,test,b,b,v,last],
      change [step,a,u,branch,b,v,last],change [step,a,u,test,b,wrong,last],
      change [{step with kind := .Assume aim},a,u,test,b,v,last],
      change [step,a,u,test,wrongType,v,last],change [step,a,u,test,b,v,a,last],
      code.set 4 {x with kind := .Ghost (.AssertBy no [step,a,u,test,b,v,last])}] do
    treeEdit {p with fns := p.fns.set 5 {f with body := some bad}} 7

private def ordered (bs : List UInt8) : IO Unit := do
  let some (p,f,_) := Erased.Universal.verify bs (· == 5) id 64 5 .U32 | failed "mixed proof"
  let some gs := Erased.goals p f 64 | failed "mixed proof goals"
  unless gs.map (·.binders.length) == [8,5,7,7,6,6,8,8,8,8,7,5,5] do failed "mixed scopes"
  IO.println "function 5"
  for row in erasedRows p f gs do IO.println row
  let mut stripped := 0
  for g in gs do
    if Erased.Universal.admits {g with claim := .prop false} then failed "false mixed claim"
    if !Erased.Universal.admits {g with hyps := []} then stripped := stripped + 1
  unless stripped == 11 do failed "mixed premises"
  for x in [0,1,2,128,4294967295] do run p 5 7 1 x
  orderChanges p f

def main (args : List String) : IO Unit := do
  let [path,lib,extra,arms,bound,deeperPath,finitePath,namePath,orderPath] := args | failed "expected nine Core files"
  fixture (← IO.FS.readBinFile path).data.toList
  prost (← IO.FS.readBinFile lib).data.toList
  tree (← IO.FS.readBinFile extra).data.toList
  choices (← IO.FS.readBinFile arms).data.toList
  localProofs (← IO.FS.readBinFile bound).data.toList
  deeper (← IO.FS.readBinFile deeperPath).data.toList
  exhaustive (← IO.FS.readBinFile finitePath).data.toList
  names (← IO.FS.readBinFile namePath).data.toList
  ordered (← IO.FS.readBinFile orderPath).data.toList
  IO.println ("13 goals proved, 2 verified entries, 10 matched returns, 30 matched limits, " ++
    "13 false claims, 10 missing contexts, 2 unsupported reads and 13 decoded edits rejected, " ++
    "44 proST rows, 16 nested goals proved with 5 matched returns, 15 limits, " ++
    "16 false claims, 14 stripped contexts and 10 decoded edits rejected, " ++
    "14 match goals proved with 5 matched returns, 15 limits, 14 false claims, " ++
    "12 stripped contexts and 11 decoded edits rejected, " ++
    "12 local goals proved with 5 matched returns, 15 limits, 12 false claims, " ++
    "10 stripped contexts and 10 decoded edits rejected, " ++
    "8 deep goals proved with 5 matched returns, 15 limits, 8 false claims, " ++
    "6 stripped contexts and 10 decoded edits rejected, " ++
    "9 finite match goals proved with 5 matched returns, 15 limits, 9 false claims, " ++
    "7 stripped contexts and 14 decoded edits rejected, " ++
    "11 named goals proved with 5 matched returns, 15 limits, 11 false claims, " ++
    "9 stripped contexts and 14 decoded edits rejected, " ++
    "13 mixed goals proved with 5 matched returns, 15 limits, 13 false claims, " ++
    "11 stripped contexts and 10 decoded edits rejected")
