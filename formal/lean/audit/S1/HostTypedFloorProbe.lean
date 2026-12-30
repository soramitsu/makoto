import HostTypedFloorFrame

/-! Exercise an amended Windows Codec package with an outer caller, a
    spawning activation and nested ordinary calls in both handle slots.
    Check both refusals against successful unprotected executions. -/
open Makoto.S1 Schema Cooperative Network Raw.Full
open Typed
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def budget : Raw.Budget := ⟨256,9⟩
private def span := Span.mk 0 0 0
private def word : Schema.Ty := .Int .U16
private def literal (n : Nat) : Schema.Operand := .Const (.Int (toString n) .U16)
private def code (base : Nat) (body : List StmtKind) : Raw.Block :=
  body.zipIdx.map fun x => Stmt.mk x.1 (base + x.2) span
private def fn (name : String) (args : List Param) (types : List Schema.Ty) (body : Raw.Block) :
    Func :=
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  ⟨⟨"main",name⟩,false,false,false,false,[],args,.Unit,locals,[],[],none,[],
    [.Alloc,.Thread],some body,none,false,span⟩

private inductive Mode where | normal | reenter | overwrite

private def sample (p : Program) (mode : Mode) (v : Nat) : IO Program := do
  let k := p.fns.length
  let arg := literal v
  let call := fun d => StmtKind.Call (some d) (.Fn 10) [.Value arg] []
  let launch := StmtKind.Spawn 1 10 [arg]
  let choose := StmtKind.Switch (.Move 1) [
    ⟨.Bind 1 [some 2],code 10 [call 4,.Return none]⟩,⟨.None,code 20 [.Return none]⟩]
  let first := match mode with
    | .normal => [launch,call 3,choose]
    | .reenter => [launch,.Return none]
    | .overwrite => [launch,.Let 1 .None,.Drop ⟨1,[]⟩,choose]
  let holder := fn "holder" [⟨0,.Value⟩] [.Bool,.Option (.Task word),.Task word,word,word]
    (code 0 [.If (.Copy 0) (code 1 first) (code 30 [choose])])
  let invoke := fun flag => StmtKind.Call none (.Fn k) [.Value (.Const (.Bool flag))] []
  let outer := fn "outer" [] [] (code 0 [invoke true,invoke false,.Return none])
  let q := {p with fns := p.fns ++ [holder,outer],entry := some (k+1)}
  let some (size,bits) := Windows.CoreBytes.encode 256 (Schema.encode q) | fail "encode"
  let some r := Raw.decode ((List.range size).map fun i => (bits >>> (8*i)).toUInt8) |
    fail "decode"
  return r

private def plainStep {C : Type} (cur : Raw.Cursor C) (p : Program) (f : Func)
    (c : Raw.Config C) (s : Calls.State) : IO (Raw.Config C × Calls.State) := do
  let .ok d := effectAt cur Calls.engine p f s c.live.stack | fail "unprotected effect"
  let e := Raw.step cur p budget d.advice c
  unless Calls.shape p d.data && e.status == .running && d.result.isNone do
    fail "unprotected execution"
  return (e.state,d.data)

private def binding {C : Type} (cur : Raw.Cursor C) (q : Raw.Config C) : Bool := Id.run do
  let .block c :: _ := q.live.stack | return false
  let some (stmt,_) := cur.fetch c | return false
  let .Switch (.Move 1) [⟨.Bind 1 [some 2],_⟩,⟨.None,_⟩] := stmt.kind | return false
  return true

private def exercise {C : Type} (cur : Raw.Cursor C) (p : Program)
    (mode : Mode) (v : Nat) : IO Unit := do
  let some id := p.entry | fail "entry"
  let some f := p.fns[id]? | fail "launcher"
  let some init := Raw.beginAt cur p id | fail "control"
  let some store := Calls.prepare p f [] | fail "locals"
  let (holder,m) ← plainStep cur p f init (Calls.boot f id store budget)
  let (launch,s) ← plainStep cur p f holder m
  let some tr := Spawn.atSite cur p launch s | fail "spawn"
  let event := Raw.step cur p budget {} launch
  let q := event.state
  let t := tr.parent
  unless event.status == .running && tr.dst == 1 && tr.args == [number v .U16] &&
      t.saved.length == 1 && (Fork.guarded cur p f budget 0 q t 1).isSome do
    fail "holder not reached"
  match mode with
  | .normal =>
    let .success worker := Calls.enter p 10 tr.args budget 80 | fail "Codec"
    let steps := worker.choices.length + 1
    let some (mid,u) := Fork.guarded cur p f budget steps q t 1 | fail "before binding"
    unless binding cur mid && u.live.store.locals[3]? == some (number v .U16) &&
        u.saved.length == 1 && u.room == t.room do fail "first nested result"
    let arm := (Raw.step cur p budget {} mid).state
    let some (_,w) := Fork.guarded cur p f budget steps arm u 2 | fail "after binding"
    unless w.live.store.locals[4]? == some (number v .U16) && w.saved.length == 1 &&
        w.live.store.locals[2]? == some Raw.Full.empty do fail "second nested result"
    if (Fork.guarded cur p f budget 1 q t 1).isSome ||
        (Fork.guarded cur p f budget steps q t 3).isSome ||
        (Fork.guarded cur p f budget steps arm u 4).isSome ||
        (Fork.guarded cur p f budget 0 q t 99).isSome then fail "obstructed segment"
  | .reenter | .overwrite =>
    let (a,x) ← plainStep cur p f q t
    let (b,y) ← plainStep cur p f a x
    let (count,mid,u) ← match mode with
      | .reenter => do
        unless x.saved.isEmpty && y.saved.length == 1 do fail "activation did not change"
        let (c,z) ← plainStep cur p f b y
        pure (3,c,z)
      | _ => do
        unless x.live.store.locals[1]? == some (.node .none []) &&
            !Fork.Floor.clear cur 1 q.live.stack do fail "slot was not overwritten"
        pure (2,b,y)
    unless binding cur mid && q.live.fid == mid.live.fid &&
        q.saved.map (·.fid) == mid.saved.map (·.fid) &&
        t.live.fid == u.live.fid && t.saved.map (·.fid) == u.saved.map (·.fid) &&
        t.room == u.room && u.live.store.locals[1]? == some Raw.Full.empty &&
        u.live.store.locals[2]? == some Raw.Full.empty do fail "control endpoints"
    if (Fork.guarded cur p f budget count q t 1).isSome then fail "accepted broken lifetime"

def main (args : List String) : IO Unit := do
  let root::_ := args | fail "provide Windows Core directory"
  let some base := Raw.decode (← IO.FS.readBinFile (System.FilePath.mk root / "codec.json")).data.toList |
    fail "missing Codec Core"
  unless base.package == "codec" do fail "package"
  for v in [0,4660,65535] do
    for mode in [Mode.normal,.reenter,.overwrite] do
      let p ← sample base mode v
      exercise Raw.machine p mode v
      exercise Raw.source p mode v
  IO.println "12 protected nested Codec segments across both cursors."
  IO.println "Rejected 6 same-function reentries, 6 transient overwrites and 24 invalid cuts or slots."
