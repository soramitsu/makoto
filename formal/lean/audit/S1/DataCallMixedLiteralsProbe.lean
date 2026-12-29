import DataCallMixedLiterals
import DataSubsetCert

/-! Replay the two calls with a literal, two shared places and a
    mutable output. Check the actual argument frame of the first call.
    The subsequent console output remains outside this rule. -/
open Makoto.S1 Schema Raw Full Goal Calls Calls.Separation Local.Pre.StoreView
set_option autoImplicit false

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

private def frame (p : Program) (f : Func) (code : Block) (args : List Arg) : IO Unit := do
  let some initial := Calls.prepare p f [] | failed "caller"
  let mut s := initial
  for x in code.take 5 do
    let .ok out := Calls.inside f s x.kind | failed "prefix execution"
    s := out.data
  let some bs := Constant.bytes p 1 | failed "literal"
  let state : Calls.State := ⟨⟨6,s,[],[],none⟩,noInput,[],1⟩
  let .ok run := Calls.call p state (some 4) 7 args [] | failed "call"
  let live := run.data.live
  unless bs.length == 10 && live.views == [0,1,2] && live.back == [(3,some ⟨3,[]⟩)] &&
      live.store.locals[1]? == some (Constant.value bs) do failed "wrong loan origin"
  let some (outs,_) := Calls.collect live.views live.back live.store | failed "collect"
  let [caller] := run.data.saved | failed "saved frame"
  let some after := Calls.restore caller.views outs caller.store | failed "restore"
  unless after.locals == s.locals do failed "changed caller"

private def trial (p : Program) : IO Unit := do
  let some f := p.fns[6]? | failed "caller"
  let some g := p.fns[7]? | failed "callee"
  let some code := f.body | failed "body"
  let mut st := Static.begin f
  let mut seen := 0
  for x in code do
    if x.site == 18 then
      let .Call dst (.Fn i) args ghosts := x.kind | failed "console"
      let some (.bytes _) := printSite p dst i args ghosts | failed "print_bytes"
      unless seen == 2 && (Calls.stmt Mixed.rule p f x st).isNone do failed "console boundary"
      return
    if x.site == 5 || x.site == 10 then
      let .Call dst (.Fn 7) args [] := x.kind | failed "target"
      let [.Shared _,.Const 1,.Shared _,.Mut q] := args | failed "argument list"
      unless !(Scan.needed g args) && (handed p f st g args).isNone &&
          (Mixed.rule p f st g args).isSome do failed "literal route"
      for bad in [args.set 1 (.Const p.consts.length),args.set 0 (.Shared q),
          args.set 3 (.Shared q),args.set 1 (.Mut q)] do
        if (Mixed.rule p f st g bad).isSome then failed "changed argument"
      let some c := p.consts[1]? | failed "constant table"
      let wrong := {p with consts := p.consts.set 1 {c with ty := .Array .Bool 10}}
      if (Mixed.rule wrong f st g args).isSome then failed "wrong element type"
      if (Calls.callee Mixed.rule p f st none 7 args []).isSome || dst.isNone then
        failed "missing destination"
      if x.site == 5 then frame p f code args
      seen := seen + 1
    let some out := Calls.stmt Mixed.rule p f x st | failed s!"refused site {x.site}"
    let some next := out.next | failed "early exit"
    st := next
  failed "missing byte output"

def main (paths : List String) : IO Unit := do
  let some file := paths.find? (fun s => s.endsWith "crypto.json") | failed "missing package"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Subset.readCore bs | failed "canonical Core"
  unless p.package == "crypto" && !Calls.accepts Mixed.rule p do failed "package verdict"
  trial p
  IO.println "Mixed literals: two calls checked, three views, one exclusive loan, caller restored."
  IO.println "Rejected 12 call edits and retained the byte output refusal at site 18."
