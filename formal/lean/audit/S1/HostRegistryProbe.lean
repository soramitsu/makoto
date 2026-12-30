import HostRegistrySource

/-! Check the actual Windows listener, then isolate three small
    control schedules by replacing its two task bodies. These edits
    exercise the scheduler, not the data validator. -/
open Makoto.S1 Schema Cooperative Network
set_option autoImplicit false
set_option maxRecDepth 8192

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def codes : Codes Nat := ⟨0,1,2⟩
private def mark (k : StmtKind) : Stmt := ⟨k,0,⟨0,0,0⟩⟩
private def invoke (i : Nat) := mark (.Call none (.Fn i) [] [])
private def ret := mark (.Return none)
private def create := mark (.Spawn 0 14 [])
private def budget : Raw.Budget := ⟨64,8⟩

private def checkStacks {C : Type} (s : Network.System C Nat) : IO Unit := do
  let .live := s.pool.stop | fail "inactive"
  let all := Registry.full s.pool
  let keys := ids all
  unless keys.eraseDups == keys && keys.all (fun i => 0 < i && i < s.pool.next) do fail "ids"
  for t in all do
    unless (s.stack t.status.id).isSome == t.status.result.isNone do fail "stack"

private def trial {C : Type} (cur : Raw.Cursor C) (p : Program) (seed : Seed)
    (mode : Nat) : IO Unit := do
  let mut s : Network.System C Nat := Network.initial cur p 10 seed
  let mut child := false
  for _ in [:12] do
    match s.pool.stop with
    | .live =>
      checkStacks s
      let i := s.pool.current.id
      child := child || i == 2
      let arg := if i == 2 then 1 else if mode != 2 && s.pool.spent ≥ 2 then never else 2
      let a : Network.Answer Nat := ⟨{},true,arg,10*i,0,Nat.add⟩
      s := tick cur p budget codes s a
    | .returned 10 =>
      unless child && s.pool.seed != seed && s.pool.next == 3 && (s.stack 2).isNone do fail "worker not reclaimed"
      let expected := if mode == 2 then 20 else 0
      unless s.pool.log.any (fun row => match row with
        | (1,.data value) => value == expected
        | _ => false) do fail "wake reply"
      return
    | .returned n => fail s!"wrong return {mode} {seed} {n}"
    | .invalid => fail s!"invalid {mode} {seed} {s.pool.spent}"
    | .deadlock => fail s!"deadlock {mode} {seed} {s.pool.spent}"
    | .fault why => fail s!"fault {mode} {seed} {repr why}"
  fail "no return"

def main (args : List String) : IO Unit := do
  let [file] := args.filter (·.endsWith "echo.json") | fail "expected echo.json"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some p := Registry.check bytes 64 10 | fail "listener"
  let some parent := p.fns[10]? | fail "entry"
  let some worker := p.fns[14]? | fail "closure"
  let some switcher := p.fns[0]? | fail "yield"
  let some ext := p.fns[35]? | fail "external"
  let erased := {p with fns := p.fns.set 14 {worker with body := none}}
  if Registry.checks erased 64 || Registry.checks p 1 || Registry.defined p 35 ||
      Registry.defined p p.fns.length || (Registry.check (bytes ++ [0]) 64 10).isSome then
    fail "missing closure, shallow scan, invalid start or trailing byte"
  for mode in [:3] do
    let pre := if mode == 1 then [invoke 36] else []
    let main := [create] ++ pre ++ [invoke 0,invoke (if mode == 2 then 35 else 37),ret]
    let work := if mode == 2 then [ret] else [invoke 38,ret]
    let fs := (p.fns.set 10 {parent with body := some main}).set 14 {worker with body := some work}
    let gs := fs.set 0 {switcher with intrinsic := some (.Sync .TaskYield)}
    let q := {p with fns := gs.set 35 {ext with intrinsic := some (.Sync .TaskJoin)}}
    unless Registry.checks q 64 do fail "control scan"
    for n in [:16] do
      trial Raw.source q (BitVec.ofNat 64 n) mode
      trial Raw.machine q (BitVec.ofNat 64 n) mode
  IO.println "Echo scan, five refusals and 96 park, detach or join schedules checked."
