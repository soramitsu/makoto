import HostTypedSpawnDenied
import HostTypedForkResult

/-! Append a parent to the decoded Windows Codec program. The child
    receives a copied input, a literal or a moved box. The scheduler
    owns the handle. A separate round trip executes on the parent
    before it joins, then the parent adds the worker's reply. -/
open Makoto.S1 Schema Cooperative Network Raw.Full
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def codes : Codes Raw.Full.Value := ⟨unit,bit true,bit false⟩
private def budget : Raw.Budget := ⟨128,8⟩
private def word : Schema.Ty := .Int .U16
private def span := Span.mk 0 0 0
private def stmt (i : Nat) (op : StmtKind) := Stmt.mk op i span
private def literal (n : Nat) : Schema.Operand := .Const (.Int (toString n) .U16)
private def roundTrip (dst : Nat) (x : Schema.Operand) :=
  StmtKind.Call (some dst) (.Fn 10) [.Value x] []

private inductive Mode where
  | copied | constant | moved
  deriving BEq, Repr

private def Mode.operand : Mode → Schema.Operand
  | .copied => .Copy 0
  | .constant => literal 65535
  | .moved => .Move 0

private def Mode.input (m : Mode) (n : Nat) :=
  if m == .moved then boxed 71 (number n .U16) else number n .U16

private def procedure (label : String) (types : List Schema.Ty) (body : Raw.Block)
    (effects : List Schema.Effect := []) : Func :=
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  ⟨⟨"main",label⟩,false,false,false,false,[],[⟨0,.Value⟩],word,locals,
    [],[],none,[],effects,some body,none,false,span⟩

private def unbox := procedure "unbox" [.Box word,word,word]
  [stmt 0 (.Let 1 (.Unbox (.Move 0))),stmt 1 (roundTrip 2 (.Copy 1)),
   stmt 2 (.Return (some (.Copy 2)))]

private def joinFn : Func :=
  let f := procedure "join" [.Task word] [] [.Thread]
  {f with
    name := ⟨"@builtin","task_join"⟩,body := none,intrinsic := some (.Sync .TaskJoin),
    ensures := [⟨⟨.Bool true,.Bool,span⟩,.Intrinsic,span⟩]}

private def parent (m : Mode) (child joinId : Nat) :=
  let extra := stmt 3 (.If (.Copy 2) [stmt 4 (roundTrip 4 (literal 17))] [])
  let yes := [extra,stmt 5 (.Call (some 5) (.Fn joinId) [.Value (.Move 3)] []),
    stmt 6 (.Let 6 (.Binary .AddWrap (.Copy 4) (.Copy 5))),stmt 7 (.Return (some (.Copy 6)))]
  let no := [stmt 8 (.Return (some (literal 87)))]
  let handle := Schema.Ty.Task word
  let src := if m == .moved then Schema.Ty.Box word else word
  procedure "parent" [src,.Option handle,.Bool,handle,word,word,word]
    [stmt 0 (.Spawn 1 child [m.operand]),stmt 1 (.Let 2 (.Use (.Const (.Bool true)))),
     stmt 2 (.Switch (.Move 1) [⟨.Bind 1 [some 3],yes⟩,⟨.None,no⟩])] [.Thread,.Alloc]

private def programs (root : String) : IO (List (Mode × Program)) := do
  let file := System.FilePath.mk root / "codec.json"
  let some p := Raw.decode (← IO.FS.readBinFile file).data.toList | fail "Codec input"
  let some codec := p.fns[10]? | fail "Codec child"
  unless p.package == "codec" && codec.name.name == "round_trip" do fail "wrong input"
  let j := p.fns.length
  let mut results := []
  for m in [Mode.copied,.constant,.moved] do
    let id := if m == .moved then j else 10
    let fs := p.fns ++ [unbox,joinFn,parent m id (j+1)]
    let q := {p with fns := fs,entry := some (j+2)}
    let some (size,bits) := Windows.CoreBytes.encode 256 (Schema.encode q) | fail "encode parent"
    let some r := Raw.decode ((List.range size).map fun i => (bits >>> (8*i)).toUInt8) |
      fail "decode parent"
    results := (m,r)::results
  return results

private def beginCall (p : Program) (mode : Mode) (n : Nat) : IO (Nat × Func × Calls.State) := do
  let some i := p.entry | fail "entry"
  let some f := p.fns[i]? | fail "parent"
  let some s := Calls.prepare p f [mode.input n] | fail "parent arguments"
  return (i,f,Calls.boot f i s budget)

private abbrev ReplyRow := Network.Answer Raw.Full.Value
private abbrev Tasks (C : Type) := Network.System C Raw.Full.Value
private def localAnswer : ReplyRow := Typed.encode unit {}

private def controls {C : Type} (cur : Raw.Cursor C) (p : Program) (cfg : Raw.Config C)
    (s : Calls.State) (t : Typed.Spawn.Transfer) (mode : Mode) : IO Unit := do
  let some f := p.fns[s.live.fid]? | fail "caller"
  let some d := f.locals[1]? | fail "slot"
  let g := t.fn
  let atParent := fun f => {p with fns := p.fns.set s.live.fid f}
  let atChild := fun f => {p with fns := p.fns.set t.fid f}
  let slot := fun d => atParent {f with locals := f.locals.set 1 d}
  for bad in [atParent {f with effects := []},atParent {f with effects := [.Thread]},
      atParent {f with effects := [.Alloc]},slot {d with ghost := true},
      slot {d with ty := .Option (.Task .Bool)},atChild {g with params := [⟨0,.Ref⟩]},
      atChild {g with effects := [.Io]},atChild {g with body := none}] do
    if (Typed.Spawn.atSite cur bad cfg s).isSome then fail "invalid declaration accepted"
  let st := s.live.store
  let some busy := st.replace 1 (.node .none []) | fail "occupy target"
  let ticket := {st with tickets := [⟨1,[],2,1,0⟩]}
  for bad in [busy,ticket,{st with locals := st.locals.dropLast}] do
    if (Typed.Spawn.atSite cur p cfg (Typed.Spawn.after s bad)).isSome then fail "invalid store"
  if (Typed.Spawn.atSite cur p {cfg with saved := [cfg.live]} s).isSome ||
      (Typed.Spawn.atSite cur p {cfg with live := {cfg.live with fid := t.fid}} s).isSome ||
      (Typed.Spawn.capture p s 1 p.fns.length t.ops).isSome ||
      (Typed.Spawn.capture p s 0 t.fid t.ops).isSome then fail "bad frame, target or destination"
  let wrong := if mode == .moved then Schema.Operand.Copy 0 else .Move 0
  for args in [[],[wrong],[.Copy 80],[.Const (.Bool true)],t.ops ++ t.ops] do
    if (Typed.Spawn.capture p s 1 t.fid args).isSome then fail "invalid capture"
  if mode == .moved then
    let stacked := {cfg with saved := [cfg.live]}
    let shared := {s with saved := [{s.live with views := [0]}]}
    unless Calls.shape p shared && Calls.engine.books shared == [71] &&
        (Typed.Spawn.aliases shared).contains 71 do fail "unexercised alias"
    for bad in [shared,{s with saved := [s.live]},{s with live := {s.live with views := [0]}}] do
      if (Typed.Spawn.capture p bad 1 t.fid t.ops).isSome then fail "aliased box accepted"
    if (Typed.Spawn.atSite cur p stacked shared).isSome then fail "borrowed box escaped"

private def nextStmt {C : Type} (cur : Raw.Cursor C) (q : Raw.Config C) : Option StmtKind := do
  let .block code :: _ := q.live.stack | none
  let (stmt,_) ← cur.fetch code
  return stmt.kind

private def waiting {C : Type} (cur : Raw.Cursor C) (p : Program) (x : Tasks C)
    (s : Calls.State) (t : Typed.Spawn.Transfer) (id n : Nat) (mode : Mode) :
    IO (Tasks C × Calls.State × List ReplyRow) := do
  let some q := x.stack 1 | fail "missing joiner"
  let some (.Call (some dst) (.Fn j) [.Value (.Move handle)] []) := nextStmt cur q |
    fail "join source"
  unless dst == 5 && handle == 3 && j+2 == p.fns.length &&
      s.live.store.locals[4]? == some (number 17 .U16) && s.saved.isEmpty do
    fail "intervening call or join slot"
  let join := {localAnswer with arg := id}
  let wrong := tick cur p budget codes x {join with arg := id+1}
  let .invalid := wrong.pool.stop | fail "absent child joined"
  let y := tick cur p budget codes x join
  let .live := y.pool.stop | fail "join did not dispatch"
  let [other] := y.pool.rest | fail "expected sole peer"
  let some spawned := y.stack id | fail "missing worker"
  let some parentCfg := y.stack 1 | fail "missing parent"
  unless other.status.id == 1 && other.status.wait == .join id &&
      y.pool.current.id == id && y.pool.spent == x.pool.spent+1 && y.pool.seed == x.pool.seed &&
      spawned.live.fid == t.fid && spawned.ticks == 0 && spawned.saved.isEmpty &&
      parentCfg.ticks == y.pool.spent && parentCfg.live.fid == s.live.fid do fail "join state"
  let balance := Typed.Fork.balance budget x.pool
  let event := Typed.Fork.event cur p budget x.pool q join
  unless balance.steps + y.pool.spent == budget.steps &&
      event.status == .switched && event.mark == .yield &&
      event.state.ticks == parentCfg.ticks do fail "join charge"
  let .success out := Calls.enter p t.fid t.args balance 512 | fail "child entry"
  let value := if mode == .constant then 65535 else n
  unless out.value == number value .U16 &&
      Calls.engine.books out.memory == (if mode == .moved then [71] else []) do fail "child value"
  let replies := Typed.supply unit out.value out.choices
  let paid := y.pool.spent + out.state.ticks
  let short := {budget with steps := paid-1}
  let .rejected .limit _ count := Calls.enter p t.fid t.args (Typed.Fork.balance short x.pool) 512 |
    fail "accepted underfunded child"
  unless count == out.state.ticks do fail "wrong relative cutoff"
  let cut := Network.run cur p short codes y replies
  let .fault .steps := cut.pool.stop | fail "missing child budget cut"
  unless cut.pool.spent == paid && (cut.stack id).isSome do fail "failed child removed"
  let z := Network.run cur p budget codes x (join::replies)
  let .live := z.pool.stop | fail "worker did not resume parent"
  let [(1,.data reply),(1,.handle (some task))] := z.pool.log | fail "delivery"
  let some resumed := z.stack 1 | fail "lost parent"
  unless z.pool.current.id == 1 && z.pool.current.wait == .ready && z.pool.current.wake.isNone &&
      z.pool.rest.isEmpty && z.pool.spent == paid && z.pool.seed == x.pool.seed &&
      (z.stack id).isNone && id == task && reply == out.value &&
      resumed.ticks == parentCfg.ticks && resumed.live.fid == parentCfg.live.fid do
    fail "worker restoration"
  let some (.Let 6 (.Binary .AddWrap (.Copy 4) (.Copy 5))) := nextStmt cur resumed |
    fail "wrong parent continuation"
  let some st := s.live.store.replace dst reply | fail "delivery slot"
  let after := Typed.Spawn.after s st
  unless Calls.shape p after do fail "delivered wrong type"
  return (z,after,join::replies)

private def verifyLocal {C : Type} (cur : Raw.Cursor C) (p : Program) (x : Tasks C)
    (q : Raw.Config C) (a : ReplyRow) (fid : Nat) : IO Unit := do
  let .live := x.pool.stop | fail "stopped before join"
  let .ordinary := command cur p q | fail "nonlocal operation before join"
  let [waiter] := x.pool.rest | fail "missing waiting worker"
  let [(1,.handle (some 2))] := x.pool.log | fail "changed pending handle"
  let some child := x.stack 2 | fail "lost waiting worker"
  unless (Typed.Fork.event cur p budget x.pool q a).status == .running &&
      x.pool.current.id == 1 && waiter.status.id == 2 && child.ticks == 0 &&
      child.live.fid == fid && child.saved.isEmpty do fail "worker ran before join"

private def exercise {C : Type} (cur : Raw.Cursor C) (p : Program) (mode : Mode)
    (n : Nat) (seed : Seed) (grant : Bool) : IO Nat := do
  let (i,f,s) ← beginCall p mode n
  let start : Tasks C := Network.initial cur p i seed
  let some cfg := start.stack 1 | fail "entry stack"
  let some t := Typed.Spawn.atSite cur p cfg s | fail "decoded transfer"
  let some prepared := Calls.prepare p t.fn t.args | fail "child store"
  let moved := mode == .moved
  let src := mode.input n
  let arg := if mode == .constant then number 65535 .U16 else src
  unless t.dst == 1 && t.args == [arg] && t.child.locals == prepared.locals &&
      t.parent.live.store.locals[0]? == some (if moved then Raw.Full.empty else src) &&
      t.parent.live.store.locals[1]? == some Raw.Full.empty &&
      Calls.engine.books t.parent == [] && t.child.inventory == (if moved then [71] else []) do
    fail "transfer inventory"
  if n == 0 && seed == 0 && grant then controls cur p cfg s t mode
  let launch := {localAnswer with allocation := grant}
  let mut x := tick cur p budget codes start launch
  let [(1,.handle handle)] := x.pool.log | fail "no handle"
  unless handle == (if grant then some 2 else none) && x.pool.current.id == 1 &&
      x.pool.spent == 1 && (x.stack 2).isSome == grant do fail "spawn result"
  let mut data := if grant then t.parent else Typed.Spawn.decline t
  if !grant then
    unless Calls.shape p data && Calls.engine.books data == Calls.engine.books s &&
        Calls.engine.gone data == (if moved then [71] else []) do fail "lost refused owner"
  let mut trace := [launch]
  let mut selected := false
  let mut joined := false
  let mut nested := false
  for _ in [:80] do
    let some q := x.stack 1 | fail "parent continuation"
    if (Typed.Spawn.atSite cur p q data).isSome then fail "spawn found twice"
    if let .sync .TaskJoin := command cur p q then
      let some id := handle | fail "join on refusal"
      unless selected && nested && !joined do fail "early or repeated join"
      let (z,m,rows) ← waiting cur p x data t id n mode
      trace := trace ++ rows
      x := z
      data := m
      joined := true
    else if let some (.Switch (.Move 1) [⟨.Bind 1 [some 3],_⟩,⟨.None,_⟩]) := nextStmt cur q then
      -- No scheduler handle is placed in the ordinary value store.
      let a := Typed.encode unit {arm := if handle.isSome then 0 else 1}
      if grant then verifyLocal cur p x q a t.fid
      x := tick cur p budget codes x a
      trace := trace ++ [a]
      selected := true
    else
      let .ordinary := command cur p q | fail "unexpected service"
      let .ok d := effectAt cur Calls.engine p f data q.live.stack | fail "ordinary parent effect"
      unless Calls.shape p d.data && q.live.fid == data.live.fid do fail "parent shape"
      let a := Typed.encode (d.result.getD unit) d.advice
      if grant && !joined then verifyLocal cur p x q a t.fid
      trace := trace ++ [a]
      data := d.data
      x := tick cur p budget codes x a
      if data.live.fid == 10 then nested := true
      if let some value := d.result then
        let expected := if !grant then 87 else ((if mode == .constant then 65535 else n) + 17) % 65536
        let .returned answer := x.pool.stop | fail "parent exit"
        let replay := Network.run cur p budget codes start trace
        let .returned same := replay.pool.stop | fail "full replay"
        unless selected && joined == grant && nested == grant && Calls.finish p data value &&
            value == number expected .U16 && answer == value && same == value &&
            replay.pool.spent == x.pool.spent && replay.pool.next == (if grant then 3 else 2) &&
            (replay.stack 1).isNone && (replay.stack 2).isNone do fail "joined result"
        return trace.length
  fail "parent unfinished"

def main (args : List String) : IO Unit := do
  let root::_ := args | fail "provide Windows Core directory"
  let mut runs := 0
  let mut turns := 0
  for (m,p) in ← programs root do
    for n in [0,1,4660,65535] do
      for seed in [0,197] do
        for grant in [true,false] do
          let a ← exercise Raw.source p m n seed grant
          let b ← exercise Raw.machine p m n seed grant
          unless a == b do fail "cursor mismatch"
          runs := runs+2
          turns := turns+a+b
  unless runs == 96 && turns == 2688 do fail "changed trace length"
  IO.println s!"{runs} typed transfers and scheduler replays, {turns} answers."
  IO.println "Completed 48 joins, exercised 48 refused launches and rejected 128 invalid transfers."
