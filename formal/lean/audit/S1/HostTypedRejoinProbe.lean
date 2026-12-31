import HostTypedForkVerify

/-! A child opens a box and returns the payload. In the parent a second
    box is consumed by an intervening call to Codec. Joining must preserve
    that retirement and recover an integer or an owned inner box.
    The caller, child and resumed caller each read a distinct byte.
    The input also contains a clean EOF and then another response. -/
open Makoto.S1 Schema Cooperative Network Raw.Full
open Typed
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def codes : Codes Raw.Full.Value := ⟨unit,bit true,bit false⟩
private def budget : Raw.Budget := ⟨128,8⟩
private def word : Schema.Ty := .Int .U16
private def span := Span.mk 0 0 0
private def procedure (label : String) (params : Nat) (types : List Schema.Ty)
    (ret : Schema.Ty) (body : List StmtKind) (effects : List Schema.Effect := []) : Func :=
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  let args := (List.range params).map fun k => Param.mk k .Value
  let code := body.zipIdx.map fun x => Stmt.mk x.1 x.2 span
  ⟨⟨"main",label⟩,false,false,false,false,[],args,ret,locals,
    [],[],none,[],effects,some code,none,false,span⟩

private def encoded (q : Program) : IO (List UInt8) := do
  let some (size,bits) := Windows.CoreBytes.encode 256 (Schema.encode q) | fail "encoding"
  return (List.range size).map fun i => (bits >>> (8*i)).toUInt8

private def packageWithJoin (p : Program) (owned : Bool) : IO (Program × List UInt8) := do
  let ret := if owned then Schema.Ty.Box word else word
  let task := Schema.Ty.Task ret
  let reader := {procedure "read_byte" 0 [] Calls.byteType [] [.Io] with
    name := ⟨"@builtin","read_byte"⟩,body := none,intrinsic := some .ReadByte,
    isPublic := true,span := ⟨4294967295,0,0⟩}
  let read := fun dst => StmtKind.Call (some dst) (.Fn (p.fns.length+4)) [] []
  let child := procedure "open" 1 [.Box ret,ret,Calls.byteType] ret [
    read 2,
    .Let 1 (.Unbox (.Move 0)),.Return (some (if owned then .Move 1 else .Copy 1))] [.Io]
  let helper := procedure "decode" 1 [.Box word,word,word] word [
    .Let 1 (.Unbox (.Move 0)),.Call (some 2) (.Fn 10) [.Value (.Copy 1)] [],
    .Return (some (.Copy 2))]
  let joinFn := {procedure "join" 1 [task] ret [] [.Thread] with
    name := ⟨"@builtin","task_join"⟩,body := none,intrinsic := some (.Sync .TaskJoin),
    ensures := [⟨⟨.Bool true,.Bool,span⟩,.Intrinsic,span⟩]}
  let k := p.fns.length
  let good : Raw.Block := [
    ⟨read 8,9,span⟩,
    ⟨.Call (some 4) (.Fn (k+1)) [.Value (.Move 1)] [],2,span⟩,
    ⟨.Call (some 5) (.Fn (k+2)) [.Value (.Move 3)] [],3,span⟩,
    ⟨read 9,10,span⟩,
    ⟨.Let 6 (if owned then .Unbox (.Move 5) else .Use (.Copy 5)),4,span⟩,
    ⟨.Let 7 (.Binary .AddWrap (.Copy 4) (.Copy 6)),5,span⟩,
    ⟨.Return (some (.Copy 7)),6,span⟩]
  let bad : Raw.Block := [⟨.Drop ⟨1,[]⟩,7,span⟩,
    ⟨.Return (some (.Const (.Int "0" .U16))),8,span⟩]
  let mainFn := procedure "resume" 2 [.Box ret,.Box word,.Option task,task,word,ret,word,word,Calls.byteType,Calls.byteType] word
    [.Spawn 2 k [.Move 0],.Switch (.Move 2) [⟨.Bind 1 [some 3],good⟩,⟨.None,bad⟩]] [.Thread,.Alloc,.Io]
  let table := p.fns ++ [child,helper,joinFn,mainFn,reader]
  let q := {p with fns := table,entry := some (k+3)}
  let bytes ← encoded q
  let some r := Raw.decode bytes | fail "decode rejoin program"
  return (r,bytes)

private abbrev Tasks (C : Type) := Network.System C Raw.Full.Value
private def ordinary {C : Type} (cur : Raw.Cursor C) (p : Program) (f : Func)
    (x : Tasks C) (s : Calls.State) : IO (Tasks C × Calls.State) := do
  let some q := x.stack 1 | fail "no local control"
  let .ordinary := command cur p q | fail "unexpected service"
  let .ok r := effectAt cur Calls.engine p f s q.live.stack | fail "data effect"
  unless Calls.shape p r.data && q.live.fid == s.live.fid && x.pool.current.id == 1 do
    fail "ordinary state"
  let y := tick cur p budget codes x (Typed.encode (r.result.getD unit) r.advice)
  if let some v := r.result then
    unless Calls.finish p r.data v do fail "invalid parent exit"
  return (y,r.data)

-- Only the actual child execution supplies a value and retirement list.
-- Also bind it to the scheduler's wake message before installing it.
private def receive {C : Type} (cur : Raw.Cursor C) (p : Program) (q : Raw.Config C)
    (s : Calls.State) (tr : Spawn.Transfer) (h : Rejoin.Handle) (b : Raw.Budget)
    (x : Tasks C) : Option Calls.State := do
  let .live := x.pool.stop | none
  let [(1,.data v),(1,.handle (some id))] := x.pool.log | none
  guard (x.pool.current.id == 1 && x.pool.rest.isEmpty && (x.stack id).isNone)
  let .success child := Calls.enter p tr.fid tr.args b 8 s.input | none
  guard (v == child.value)
  Rejoin.install cur p q s tr h id child

private def selectionControls {C : Type} (cur : Raw.Cursor C) (p : Program)
    (q : Raw.Config C) (tr : Spawn.Transfer) (id : Nat) : IO Unit := do
  let s := tr.parent
  let some st := s.live.store.replace 2 (.node .none []) | fail "option slot"
  let some selected := Rejoin.select cur p q s tr id | fail "expected binding"
  unless selected.id == id && selected.slot == 3 do fail "handle identity"
  for bad in [0,1] do
    if (Rejoin.select cur p q s tr bad).isSome then fail "invalid child id"
  if (Rejoin.select cur p q (Spawn.after s st) tr id).isSome ||
      (Rejoin.select cur p q s {tr with dst := 3} id).isSome ||
      (Rejoin.select cur p {q with saved := [q.live]} s tr id).isSome then
    fail "stale binding or occupied spawn slot"

private def refuse {C : Type} (cur : Raw.Cursor C) (p : Program) (q : Raw.Config C)
    (s : Calls.State) (tr : Spawn.Transfer) (h : Rejoin.Handle)
    (out : Calls.Good) (installed : Calls.State) (owned : Bool) : IO Unit := do
  let attempt := Rejoin.install cur p q s tr h h.id
  let edit := fun (tags : List Nat) =>
    {out with memory := Spawn.after out.memory {out.memory.live.store with retired := tags}}
  let residual := {out with memory := Spawn.after out.memory tr.child}
  for bad in [edit [],edit [71,71],edit [999],edit [91],residual,
      {out with value := bit true},{out with value := Raw.Full.empty}] do
    if (attempt bad).isSome then fail "forged or missing ownership"
  if owned then
    for forged in [71,91,999] do
      if (attempt {out with value := boxed forged (number 3 .U16)}).isSome then
        fail "inserted false owner"
  let st := s.live.store
  let some shared := st.replace 1 (boxed 71 (number 3 .U16)) | fail "alias"
  let alias := {s with live := {s.live with store := shared,views := [1]}}
  unless Calls.shape p alias && Calls.engine.books alias == [91] &&
      (Spawn.aliases alias).contains 71 do fail "expected hidden alias"
  for bad in [installed,alias,Spawn.after s {st with retired := [999]},
      Spawn.after s {st with tickets := [⟨5,[],4,1,0⟩]}] do
    if (Rejoin.install cur p q bad tr h h.id out).isSome then fail "stale data accepted"
  if (Rejoin.install cur p q s tr h (h.id+1) out).isSome ||
      (Rejoin.install cur p q s tr {h with slot := 4} h.id out).isSome ||
      (Rejoin.install cur p {q with saved := [q.live]} s tr h h.id out).isSome then
    fail "bad handle or frame"
  let j := p.fns.length-3
  let some g := p.fns[j]? | fail "join"
  for changed in [{g with intrinsic := some (.Sync .TaskDetach)},
      {g with ret := .Bool},{g with params := [⟨0,.Ref⟩]}] do
    let bad := {p with fns := p.fns.set j changed}
    if (Rejoin.install cur bad q s tr h h.id out).isSome then fail "wrong join declaration"

-- Compare the complete entry check with the separately stepped network.
-- Count the successful ordinary operations, including administrative steps.
private def checkEntry (bytes : List UInt8) (args : List Raw.Full.Value)
    (input : Calls.Oracle) (fid count spent : Nat) (out : Calls.Good)
    (v : Raw.Full.Value) (state : Calls.State) (controls : Bool) : IO Unit := do
  let sizes : Fork.Sizes := ⟨0,0,count,8,4⟩
  let some (p,index,pair) := Fork.verify bytes budget args input sizes | fail "entry check"
  let child := pair.worker
  let parent := pair.parent
  unless p.entry == some fid && index == fid && child.value == out.value &&
      child.state.ticks == out.state.ticks && child.choices.length == 3 &&
      child.memory.live.store.locals == out.memory.live.store.locals &&
      child.memory.input 0 == some 31 && Calls.engine.gone child.memory == [71] &&
      (Calls.engine.owned child.memory).isEmpty do fail "entry child"
  unless parent.value == v && parent.state.ticks == spent && parent.choices.length == 4 &&
      parent.memory.live.store.locals == state.live.store.locals &&
      parent.memory.input 0 == none && parent.memory.input 1 == some 37 &&
      Calls.engine.gone parent.memory == Calls.engine.gone state &&
      (Calls.engine.owned parent.memory).isEmpty do fail "entry parent"
  unless count == 26 && spent == 36 do fail "ordinary steps or elapsed ticks"
  if controls then
    let exactSize := {sizes with workerFuel := 3}
    let exactTime := {budget with steps := spent}
    unless (Fork.verify bytes exactTime args input exactSize).isSome do fail "exact fuel"
    for bad in [{sizes with prefixSteps := 1},{sizes with beforeArm := 1},
        {sizes with beforeJoin := count-1},{sizes with beforeJoin := count+1},
        {sizes with workerFuel := 2},{sizes with afterFuel := 3}] do
      if (Fork.verify bytes budget args input bad).isSome then fail "wrong size"
    for bad in [{budget with steps := spent-1},{budget with steps := 1},
        {budget with depth := 1},{budget with depth := 0}] do
      if (Fork.verify bytes bad args input sizes).isSome then fail "short budget"
    for bad in [[],bytes.drop 1,bytes.take (bytes.length - 1),bytes ++ [0]] do
      if (Fork.verify bad budget args input sizes).isSome then fail "bad bytes"
    for bad in [[],args.take 1,args.set 1 (boxed 71 (number 17 .U16))] do
      if (Fork.verify bytes budget bad input sizes).isSome then fail "bad entry arguments"
    -- A temporary straddles the launch. Both ordinary segments are nonempty.
    let some f := p.fns[fid]? | fail "caller declaration"
    let some [spawn,arm] := f.body | fail "caller layout"
    let temp := LocalDecl.mk (.Temp 10) (.Option .Bool) false false span
    let changed := {f with
      locals := f.locals ++ [temp]
      body := some [⟨.Let 10 .None,11,span⟩,spawn,⟨.Drop ⟨10,[]⟩,12,span⟩,arm]}
    let altered ← encoded {p with fns := p.fns.set fid changed}
    let longer := {sizes with prefixSteps := 1,beforeArm := 1}
    let some (_,_,pair') := Fork.verify altered budget args input longer |
      fail "nonempty segments"
    unless pair'.parent.state.ticks == spent + 2 && pair'.parent.value == v &&
        pair'.worker.value == child.value && pair'.parent.memory.input 1 == some 37 do
      fail "nonempty replay"
    for bad in [{longer with prefixSteps := 0},{longer with beforeArm := 0}] do
      if (Fork.verify altered budget args input bad).isSome then fail "missing segment"

private def exercise {C : Type} (cur : Raw.Cursor C) (p : Program) (owned : Bool)
    (n : Nat) (seed : Seed) (bytes : List UInt8) (controls := false) : IO Unit := do
  let some fid := p.entry | fail "entry"
  let some f := p.fns[fid]? | fail "caller"
  let payload := if owned then boxed 72 (number n .U16) else number n .U16
  let values := fun id => [boxed 71 payload,boxed id (number 17 .U16)]
  if (Calls.prepare p f (values 71)).isSome || (owned && (Calls.prepare p f (values 72)).isSome) then
    fail "duplicate input owner"
  let some store := Calls.prepare p f (values 91) | fail "parent arguments"
  let x : Tasks C := initial cur p fid seed
  let some cfg := x.stack 1 | fail "parent frame"
  let input : Calls.Oracle := fun j => [some 17,some 29,some 31,none,some 37][j]?.join
  let some tr := Spawn.atSite cur p cfg (Calls.boot f fid store budget input) | fail "capture"
  let a := Typed.encode unit {}
  let launch := tick cur p budget codes x {a with allocation := true}
  let [(1,.handle (some id))] := launch.pool.log | fail "launch"
  let some branch := launch.stack 1 | fail "switch"
  selectionControls cur p branch tr id
  let some h := Rejoin.select cur p branch tr.parent tr id | fail "arm"
  let mut z := tick cur p budget codes launch a
  let mut state := tr.parent
  let mut codec := false
  let mut count := 0
  for _ in [:40] do
    let some q := z.stack 1 | fail "parent body"
    if let .sync .TaskJoin := command cur p q then break
    if q.live.fid == 10 && state.saved.length == 2 then codec := true
    let (y,m) ← ordinary cur p f z state
    z := y
    state := m
    count := count+1
  let some q := z.stack 1 | fail "join control"
  let some dst := Rejoin.destination cur p q state tr h id | fail "join destination"
  unless codec && dst == 5 && state.live.store.retired == [91] && state.saved.isEmpty &&
      state.live.store.locals[4]? == some (number 17 .U16) do fail "missing nested effects"
  let b := Typed.Fork.balance budget z.pool
  let .success out := Calls.enter p tr.fid tr.args b 8 state.input | fail "worker"
  unless state.input 0 == some 29 && out.memory.input 0 == some 31 &&
      state.live.store.locals[8]? == some (Calls.byteValue (some 17)) &&
      out.memory.live.store.locals[2]? == some (Calls.byteValue (some 29)) do fail "worker input"
  unless out.value == payload && Calls.engine.gone out.memory == [71] do fail "worker ownership"
  let wait := tick cur p budget codes z {a with arg := h.id}
  let [peer] := wait.pool.rest | fail "waiting peer"
  unless wait.pool.current.id == id && peer.status.wait == .join id do fail "worker dispatch"
  let replay := fun v =>
    Network.run cur p budget codes wait (Typed.supply unit v out.choices)
  let done := replay out.value
  let deliver := receive cur p q state tr h b
  let some joined := deliver done | fail "installation"
  unless joined.input 0 == some 31 do fail "lost worker read"
  let wrong := number (if n == 0 then 1 else 0) .U16
  for other in (if owned then [boxed 72 wrong,boxed 71 (number n .U16),boxed 999 wrong]
      else [wrong]) do
    if (deliver (replay other)).isSome then fail "accepted a false worker message"
  unless joined.live.store.locals[5]? == some payload && joined.live.store.retired == [71,91] &&
      Calls.engine.owned joined == payload.owners && Calls.shape p joined &&
      (Calls.engine.books joined).mergeSort == store.inventory.mergeSort do
    fail "wrong restored ownership"
  refuse cur p q state tr h out joined owned
  z := done
  state := joined
  for _ in [:4] do
    let (y,m) ← ordinary cur p f z state
    z := y
    state := m
  let .returned v := z.pool.stop | fail "parent return"
  unless state.input 0 == none && state.input 1 == some 37 &&
      state.live.store.locals[9]? == some (Calls.byteValue (some 31)) do fail "resumed input"
  unless v == number ((n+17)%65536) .U16 && (z.stack 1).isNone && (z.stack id).isNone &&
      Calls.engine.owned state == [] && Calls.engine.gone state == payload.owners ++ [71,91] do
    fail "result or final retirement order"
  checkEntry bytes (values 91) input fid count z.pool.spent out v state controls

def main (args : List String) : IO Unit := do
  let root::_ := args | fail "provide Windows Core directory"
  let file := System.FilePath.mk root / "codec.json"
  let some base := Raw.decode (← IO.FS.readBinFile file).data.toList | fail "Codec"
  unless base.package == "codec" do fail "package"
  for owned in [false,true] do
    let (p,bytes) ← packageWithJoin base owned
    for n in [0,1,4660,65535] do
      for seed in [0,197] do
        exercise Raw.machine p owned n seed bytes (n == 0 && seed == 0)
        exercise Raw.source p owned n seed bytes
  IO.println "32 typed joins after nested Codec calls, 16 scalar and 16 boxed results."
  IO.println "Checked 32 byte entries at 36 ticks, two exact budgets and two longer entries at 38 ticks."
  IO.println "Refused 38 size, budget, byte and argument changes."
  IO.println "Rejected 64 changed worker messages, repeated joins and ownership edits."
