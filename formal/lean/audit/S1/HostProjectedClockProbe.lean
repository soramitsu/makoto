import HostProjectedClockPackage
import HeapRecords

/-! Check the original entry of each Windows program. In a separate
    extension prepend an exclusive dynamic reservation to a call of the
    unchanged Files main and compare both scheduler cursors. -/
open Makoto.S1 Schema Cooperative Network Raw.Full
open Typed.Clock
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def obs : HostBox.Obs := fun _ _ => []
private def codes : Codes Raw.Full.Value := ⟨number 0 .I64,bit true,bit false⟩
private def seed : Seed := 197

private def request (status : Int) : HostBox.Request obs :=
  let replies : List Host.Reply :=
    [⟨4,[65,0,67,255]⟩,⟨4,[69,78,86,10]⟩,⟨12345,[]⟩,⟨90,[]⟩,⟨status,[]⟩,⟨95,[]⟩,
     ⟨23,[]⟩,⟨1,[]⟩,⟨1,[37]⟩,⟨0,[]⟩,⟨319,[]⟩]
  let tape : HostLive.Machine.Tape obs := fun i site =>
    let r := replies[i]?.getD ⟨-4094,[]⟩
    if ok : Host.Admitted obs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback obs site.call site.initial
  ⟨7,[],⟨68,3⟩,78,fun _ => false,19,tape,Effects.World.finite [some 51],Calls.noInput⟩

private def snapshot (m : HostBox.Memory obs) :=
  let t := m.host.calls.live.store
  let w := m.host.world
  let sentinel : HostLive.Site := ⟨.UnixSeconds,0,0,[],none,[]⟩
  ((m.next,m.stock,t.locals,t.retired,t.tickets),
    (w.cursor,w.stdout,w.stderr,w.history,w.input 0),(m.host.tape 0 sentinel).val.status)

private def stopped {C : Type} (s : Network.System C Raw.Full.Value)
    (u : Meter) (out : Output obs) : Bool :=
  match s.pool.stop with
  | .returned v => v == out.value && s.pool.seed == seed && s.pool.spent == out.state.ticks &&
      s.pool.now == u.now && s.pool.log.length == u.log.length && (s.stack 1).isNone
  | _ => false

private def scheduled {C : Type} (cur : Raw.Cursor C) (p : Program) (a : HostBox.Request obs)
    (out : Output obs) (expect : Bool) : IO Unit := do
  let some rs := transcript p a out | fail "no clock transcript"
  let future := forecast codes {} rs
  let trial := Projection.launch cur p a codes seed
  unless trial.isSome == expect && future.isSome == expect do fail "clock verdict"
  if let some u := future then
    let some t := trial | fail "lost clock trace"
    let replay := run cur p a.budget codes (initial cur p a.fid seed) t.answers
    unless stopped t.state u out && stopped replay u out && t.answers.length == out.choices.length &&
        snapshot t.data == snapshot out.memory && t.history.map snapshot == out.history.map snapshot &&
        Calls.engine.books t.data.host.calls == Calls.engine.books out.memory.host.calls do
      fail "wrong typed schedule"

private def original (p : Program) (fid : Nat) : IO Unit := do
  let some f := p.fns[fid]? | fail "missing main"
  let fake := {f with intrinsic := some (.Heap .VecTryReserve)}
  unless Projection.absent p && !(Projection.absent {p with fns := p.fns.set fid fake}) do
    fail "declaration scan"
  let a : HostBox.Request obs := ⟨fid,[],⟨256,16⟩,400,fun _ => false,19,
    (fun _ site => Host.fallback obs site.call site.initial),Effects.World.finite [],Calls.noInput⟩
  let .rejected .limit 0 0 := HostReserve.Projected.enter p {a with budget := ⟨256,0⟩} |
    fail "zero depth"
  match HostReserve.enter p a,HostReserve.Projected.enter p a with
  | .rejected x j k,.rejected y l m =>
    unless p.package == "gate" && x == .limit && j == 10 && k == 218 do fail "unexpected refusal"
    unless x == y && j == l && k == m && (Projection.launch Raw.source p a codes seed).isNone &&
        (Projection.launch Raw.machine p a codes seed).isNone do fail "disagreement on rejection"
  | .success t,.success u =>
    unless p.package != "gate" do fail "gate lost fuel limit"
    unless t.value == u.value && t.state.ticks == u.state.ticks &&
        t.history.map snapshot == u.history.map snapshot && snapshot t.memory == snapshot u.memory do
      fail "disagreement on returned state"
    let expect := (launch Raw.machine p a codes seed).isSome
    scheduled Raw.source p a u expect
    scheduled Raw.machine p a u expect
  | _,_ => fail "changed outcome"

private def wrapper (op : Nat) (g : Func) : Func :=
  let sp := g.span
  let vec : Schema.Ty := .Vec (.Vec (.Int .U8))
  let size : Schema.Ty := .Int .Usize
  let types : List Schema.Ty := [vec,size,size,vec,size,.Bool,g.ret]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 3) sp
  let code : Raw.Block := [⟨.Let 3 (.Use (.Move 0)),0,sp⟩,
    ⟨.BoundsCheck 4 (.Copy 1) ⟨3,[]⟩,1,sp⟩,
    ⟨.Call (some 5) (.Fn op) [.Mut ⟨3,[.Index 4]⟩,.Value (.Copy 2)] [],2,sp⟩,
    ⟨.Call (some 6) (.Fn 7) [] [],3,sp⟩,⟨.Return (some (.Move 3)),4,sp⟩]
  ⟨⟨"projection","call_files"⟩,true,false,false,false,[],(List.range 3).map (⟨·,.Value⟩),
    vec,locals,[],[],none,[],[.Alloc] ++ g.effects,some code,none,false,sp⟩

private def body (grant : Bool) : Raw.Full.Value :=
  .node (.vec (some 1) 1)
    [.node (if grant then .vec (some 3) 10 else .vec (some 2) 1) [number 5 .U8]]

private def mixed (p : Program) : IO Unit := do
  let some op := Heap.Contracts.record (.Int .U8) "u8" .VecTryReserve | fail "intrinsic"
  let some f := p.fns[7]? | fail "Files entry"
  let fid := p.fns.length + 1
  let q := {p with fns := p.fns ++ [op,wrapper p.fns.length f],entry := some fid}
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode q) | fail "encode"
  let bs := (List.range n).map fun j => (w >>> (8*j)).toUInt8
  let some program := Raw.decodeAll bs | fail "wrapper decode"
  unless program.entry == some fid && !Projection.absent program do fail "wrapper declaration"
  let sample := {request 0 with fid := fid,args := [body false,number 1 .Usize,number 9 .Usize]}
  let .rejected .bounds 1 2 := HostReserve.Projected.enter program sample | fail "bad subscript"
  unless (Projection.launch Raw.machine program sample codes seed).isNone &&
      (Projection.launch Raw.source program sample codes seed).isNone do fail "lost bounds fault"
  for grant in [true,false] do
    for status in [0,-22] do
      let a := {request status with
        fid := fid,budget := ⟨80,5⟩,fuel := 100,oracle := (fun _ => grant),
        args := [body false,number 0 .Usize,number 9 .Usize]}
      let .rejected .invalid .. := HostReserve.enter program a | fail "expected unsupported projection"
      let .success ordinary := HostReserve.enter p (request status) | fail "original Files call"
      let .success out := HostReserve.Projected.enter program a | fail "wrapper"
      let store := out.memory.host.calls.live.store
      unless out.state.ticks == ordinary.state.ticks+5 && out.choices.length == ordinary.choices.length+5 &&
          store.locals[5]? == some (bit grant) && store.locals[6]? == some ordinary.value &&
          out.memory.host.world.history == ordinary.memory.host.world.history &&
          out.value == body grant && out.memory.next == 20 &&
          Calls.engine.books out.memory.host.calls == (if grant then [2] else []) do
        fail "changed Files result or owner partition"
      let some rs := transcript program a out | fail "no readings"
      match rs.filter (fun r => match r with | .other => false | _ => true) with
      | [.steady 90,.sleep true 5 0,.steady 95] => unless status == 0 do fail "accepted wrong wake"
      | [.steady 90,.sleep true 5 (-22),.steady 95] => unless status == -22 do fail "wrong sleep status"
      | _ => fail "clock transcript"
      scheduled Raw.machine program a out (status == 0)
      scheduled Raw.source program a out (status == 0)
      if status == 0 then
        for short in [{a with fuel := 82},{a with budget := ⟨72,5⟩},{a with budget := ⟨80,3⟩}] do
          let .rejected .limit .. := HostReserve.Projected.enter program short | fail "wrong short run"
          unless (Projection.launch Raw.machine program short codes seed).isNone &&
              (Projection.launch Raw.source program short codes seed).isNone do fail "budget bypass"
        if grant then
          let .success raw := HostReserve.Projected.entry bs a | fail "wrapper byte entry"
          unless snapshot raw.memory == snapshot out.memory && raw.value == out.value do
            fail "changed byte entry"
          let .rejected .invalid .. := HostReserve.Projected.entry bs.dropLast a | fail "truncation"

def main (args : List String) : IO Unit := do
  let root::_ := args | fail "provide Windows Core directory"
  let names := ["codec","crypto","divrem","echo","files","fill","gate","ledger",
    "mask","octet","pair","search","tls","transfer","workspace"]
  for name in names do
    let bs := (← IO.FS.readBinFile (System.FilePath.mk root / s!"{name}.json")).data.toList
    let some p := Raw.decodeAll bs | fail s!"{name} decode"
    let some fid := p.entry | fail "entry"
    unless p.package == name do fail "identity"
    original p fid
    if name == "files" then
      unless fid == 7 do fail "Files identity"
      mixed p
  IO.println "15 original entries agreed on 14 returns and one fuel limit. Declaration and depth edits passed."
  IO.println "Both cursors matched four projected Files calls, six short budgets, bad index and byte controls."
