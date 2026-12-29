import DataCallGuardSwap

/-! Execute both paths and compare the whole Windows scan with
    unguarded traversal. Count only facts added by the guard. -/
open Makoto.S1 Schema Raw Full Goal Calls Calls.Separation Local.Pre.StoreView
set_option autoImplicit false

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

private def controls : IO Unit := do
  for mode in [Guard.Swap.Variant.correct,.duplicate,.equal,.reversed,.interrupted] do
    let bytes := Guard.Swap.wire mode
    let some p := Subset.readCore bytes | failed "guarded wire decode"
    unless accepts Mixed.rule p && (Guard.checkedCore bytes 8).isSome == decide (mode = .correct) do
      failed "guarded verdict"
    let some qs := Guard.goals p 8 | failed "guarded translation"
    let signature := qs.map (fun (i,q) => (i,q.site,q.hyps.length,Guard.proves q))
    let ok := (1,some 4,1,true)
    let missing := (1,some 4,0,false)
    let expected := match mode with
      | .correct => [ok]
      | .duplicate => [ok,missing]
      | _ => [missing]
    unless signature == expected do failed "wrong guard, caller or site"
  let bytes := Guard.Swap.wire .correct
  if (Guard.checkedCore bytes 3).isSome || (Scan.checkedCore bytes).isSome then
    failed "guarded call accepted without complete scan"
  for (i,j,ys) in [(0,2,([9,8,7] : List UInt8)),(2,0,[9,8,7]),(1,1,[7,8,9])] do
    match Calls.entryAt 256 bytes 1 (Generic.values [7,8,9] i j) ⟨6,1⟩ 7 with
    | .success out =>
      unless out.state.ticks == (if i == j then 5 else 6) &&
          out.memory.live.store.locals[0]? == some (Generic.array ys) do failed "guarded result"
    | _ => failed "guarded run"
  for (i,j,site) in [(3,1,0),(2,3,1)] do
    match Calls.entryAt 256 bytes 1 (Generic.values [7,8,9] i j) ⟨6,1⟩ 7 with
    | .rejected .bounds k ticks => unless site == k && ticks == site+1 do failed "bounds origin"
    | _ => failed "missing bounds rejection"
  IO.println "Guarded swap: two swaps, one skipped, two bounds refusals, four changed guards rejected."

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

def main (files : List String) : IO Unit := do
  controls
  let mut complete := 0
  let mut verified := 0
  let mut extra := 0
  for file in files do
    let bytes := (← IO.FS.readBinFile file).data.toList
    let some p := Subset.readCore bytes | failed file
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
  IO.println s!"Windows guarded calls: {complete} full scans, {verified} verified, {extra} additional facts."
  IO.println "Windows scratch calls: 3 workspaces at 2 sites, 6 invalid sizes refused."
