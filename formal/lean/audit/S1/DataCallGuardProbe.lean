import DataCallGuardSwap

/-! Execute both paths and compare the whole Windows scan with
    unguarded traversal. Count only facts added by the guard. -/
open Makoto.S1 Schema Raw Full Goal Calls Calls.Separation Local.Pre.StoreView
set_option autoImplicit false

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

private def controls : IO Unit := do
  let good : List (Guard.Swap.Variant × Nat) :=
    [(.correct,0),(.negated,0),(.interrupted,1),(.negatedInterrupted,1),
     (.chain,3),(.negatedChain,3),(.mixed,5)]
  let bad : List Guard.Swap.Variant :=
    [.duplicate,.equal,.reversed,.negatedDuplicate,.repeated,.casted]
  let invalid : List Guard.Swap.Variant := [.changedLeft,.changedRight,.moved,.movedRight]
  for mode in good.map Prod.fst ++ bad ++ invalid do
    let bytes := Guard.Swap.wire mode
    let some p := Subset.readCore bytes | failed "guarded wire decode"
    let pass := good.any (fun pair => pair.1 == mode)
    unless accepts Mixed.rule p == !invalid.contains mode &&
        (Guard.checkedCore bytes 8).isSome == pass do failed "guarded verdict"
    let some qs := Guard.goals p 8 | failed "guarded translation"
    let signature := qs.map (fun (i,q) => (i,q.site,q.hyps.length,Guard.proves q))
    let ok := (1,some 4,1,true)
    let missing := (1,some 4,0,false)
    let expected := match mode with
      | .duplicate | .repeated => [ok,missing]
      | .negatedDuplicate => [missing,ok]
      | _ => [if pass then ok else missing]
    unless signature == expected do failed "wrong guard, caller or site"
  for (mode,delay) in good do
    let bytes := Guard.Swap.wire mode
    if (Guard.checkedCore bytes 3).isSome || (Scan.checkedCore bytes).isSome then
      failed "guarded call accepted without complete scan"
    let steps := 6 + delay
    for (i,j,ys) in [(0,2,([9,8,7] : List UInt8)),(2,0,[9,8,7]),(1,1,[7,8,9])] do
      match Calls.entryAt 256 bytes 1 (Generic.values [7,8,9] i j) ⟨steps,1⟩ (steps+1) with
      | .success out =>
        unless out.state.ticks == (if i == j then 5 else steps) &&
            out.memory.live.store.locals[0]? == some (Generic.array ys) do failed "guarded result"
      | _ => failed "guarded run"
    match Calls.entryAt 256 bytes 1 (Generic.values [7,8,9] 0 2) ⟨4+delay,1⟩ (steps+1) with
    | .rejected .limit 4 ticks => unless ticks == 5+delay do failed "guarded limit ticks"
    | _ => failed "missing guarded call limit"
    for (i,j,site) in [(3,1,0),(2,3,1)] do
      match Calls.entryAt 256 bytes 1 (Generic.values [7,8,9] i j) ⟨steps,1⟩ (steps+1) with
      | .rejected .bounds k ticks => unless site == k && ticks == site+1 do failed "bounds origin"
      | _ => failed "missing bounds rejection"
  IO.println "Guarded swap: 14 swaps, 7 skipped, 14 bounds refusals, 7 step limits, 10 edits rejected."

private def scratch (p : Program) (caller site : Nat) (sizes : List Nat) : IO Unit := do
  let some f := p.fns[caller]? | failed "scratch function"
  let some code := f.body | failed "scratch body"
  let mut state := Static.begin f
  for x in code do
    if x.site == site then
      let .Call dst target args ghosts := x.kind | failed "scratch statement"
      let actual := args.filterMap fun | .Scratch n => some n | _ => none
      unless actual == sizes && (Calls.stmt places p f x state).isNone &&
          (Calls.stmt Mixed.rule p f x state).isSome do failed "workspace admission"
      for (arg,i) in args.zipIdx do
        let .Scratch _ := arg | continue
        for size in [0,64*1024*1024+1] do
          let changed := {x with kind := .Call dst target (args.set i (.Scratch size)) ghosts}
          if (Calls.stmt Mixed.rule p f changed state).isSome then failed "workspace size"
      return
    let some out := Calls.stmt places p f x state | failed "scratch prefix"
    let some next := out.next | failed "unreachable scratch"
    state := next
  failed "missing workspace"

private def acceptedSlots (p : Program) : IO (Nat × Nat) := do
  let bodies := p.fns.zipIdx.filter fun (f,_) => f.body.isSome
  let accepted := bodies.filterMap fun (f,i) => if Calls.function Mixed.rule p f then some i else none
  let expected := match p.package with
    | "crypto" => [6,8]
    | "echo" => [6,11,12,13,15,16,17,18,19,20]
    | "files" | "tls" => [5]
    | "gate" => [6,7,8]
    | _ => bodies.map Prod.snd
  unless accepted == expected && (accepted.length == bodies.length) == Calls.accepts Mixed.rule p do
    failed s!"changed function coverage for {p.package}: {accepted}"
  return (accepted.length,bodies.length)

def main (files : List String) : IO Unit := do
  controls
  let mut complete := 0
  let mut verified := 0
  let mut extra := 0
  let mut totals : Nat × Nat := (0,0)
  for file in files do
    let bytes := (← IO.FS.readBinFile file).data.toList
    let some p := Subset.readCore bytes | failed file
    let (good,allBodies) ← acceptedSlots p
    totals := (totals.1 + good,totals.2 + allBodies)
    if p.package == "pair" then scratch p 6 10 [4,3]
    if p.package == "workspace" then scratch p 7 0 [8]
    let ran := Guard.scan p 8192
    match ran,Scan.scan p with
    | none,none => continue
    | some xs,some ys =>
      complete := complete + 1
      unless xs.length == ys.length do failed s!"site count changed for {p.package}"
      for x in xs, y in ys do
        unless x.caller == y.caller && x.site == y.site && x.target == y.target &&
            x.args.length == y.args.length && x.rows.length == y.rows.length &&
            x.required.length == y.required.length && x.sym.facts.length >= y.sym.facts.length do
          failed s!"changed call or missing facts for {p.package}"
        extra := extra + (x.sym.facts.length - y.sym.facts.length)
      let passes := Guard.verify p 8192
      unless passes == (Scan.verify p || p.package == "pair" || p.package == "workspace") do
        failed s!"changed package set for {p.package}"
      if passes then verified := verified + 1
    | _,_ => failed s!"changed scan coverage for {p.package}"
  IO.println s!"Windows ordinary calls: {totals.1}/{totals.2} bodies, exact slots checked."
  IO.println s!"Windows guarded calls: {complete} full scans, {verified} verified, {extra} additional facts."
  IO.println "Windows scratch calls: 3 workspaces at 2 sites, 6 invalid sizes refused."
