import HostTypedClockEntry
import HeapRecords

/-! Exercise allocation before and after suspension with the Files
    clock declarations. A decoded test caller uses both readings to
    request vector capacity. Check failed draws, reuse and retirement
    independently of the scheduler transcript. -/
open Makoto.S1 Schema Cooperative Network Raw.Full
open Makoto.S1.Cooperative.Network.Typed.Clock
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def obs : HostBox.Obs := fun _ _ => []
private def codes : Codes Raw.Full.Value := ⟨number 0 .I64,bit true,bit false⟩
private def seed : Seed := 197

private def fixture (root : String) : IO (List UInt8 × Program) := do
  let raw := (← IO.FS.readBinFile (System.FilePath.mk root / "files.json")).data.toList
  let some p := Raw.decodeAll raw | fail "Files decode"
  unless p.package == "files" && p.entry == some 7 do fail "Files identity"
  let n := p.fns.length
  let ty : Schema.Ty := .Int .U8
  let vec := Schema.Ty.Vec ty
  let some ops := [.VecNew,.VecTryReserve].mapM (Heap.Contracts.record ty "u8") |
    fail "heap declarations"
  let span := Span.mk 0 0 0
  let types := [vec,vec,.Int .I64,.Int .Usize,.Bool,.Int .I64,.Int .Usize,.Bool,.Int .I64]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 1) span
  let reserve := fun i => [
    StmtKind.Call (some i) (.Fn 13) [] [],
    .Let (i+1) (.Cast (.Copy i) .Usize false),
    HostReserve.kind (i+2) (n+1) 1 (.Copy (i+1))]
  let sleep := StmtKind.Call (some 8) (.Fn 12) [.Value (.Const (.Int "5" .U32))] []
  let code := [StmtKind.Call (some 0) (.Fn n) [] [],.Let 1 (.Use (.Move 0))] ++
    reserve 2 ++ [sleep] ++ reserve 5 ++ [.Return (some (.Move 1))]
  let body := code.zipIdx.map fun x => Stmt.mk x.1 x.2 span
  let f : Func := ⟨⟨"main","timed_reserve"⟩,true,false,false,false,[],[],vec,locals,
    [],[],none,[],[.Alloc,.Time],some body,none,false,span⟩
  let q := {p with fns := p.fns ++ ops ++ [f],entry := some (n+2)}
  let some (size,w) := Windows.CoreBytes.encode 256 (Schema.encode q) | fail "encode caller"
  let bytes := (List.range size).map fun i => (w >>> (8*i)).toUInt8
  let some r := Raw.decodeAll bytes | fail "decode caller"
  unless (Raw.decodeAll (bytes.take (size-1))).isNone do fail "truncated input"
  return (bytes,r)

private def request (fid next : Nat) (sleep : Int) (a b : Bool) : HostBox.Request obs :=
  let replies : List Host.Reply := [⟨5,[]⟩,⟨sleep,[]⟩,⟨next,[]⟩,⟨173,[]⟩]
  let tape : HostLive.Machine.Tape obs := fun i site =>
    let r := replies[i]?.getD ⟨-4094,[]⟩
    if ok : Host.Admitted obs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback obs site.call site.initial
  ⟨fid,[],⟨10,1⟩,10,fun j => [a,b][j-19]?.getD false,19,tape,Effects.World.finite [],Calls.noInput⟩

private def snapshot (m : HostBox.Memory obs) :=
  let t := m.host.calls.live.store
  let sentinel : HostLive.Site := ⟨.UnixSeconds,0,0,[],none,[]⟩
  (m.next,m.stock,t.locals,t.retired,m.host.world.history,(m.host.tape 0 sentinel).val.status)

private def terminalOK {C : Type} (x : Network.System C Raw.Full.Value)
    (result : Raw.Full.Value) (next : Nat) :=
  match x.pool.stop,x.pool.log with
  | .returned v,[(1,.data second),(1,.data zero),(1,.data first)] =>
    v == result && second == number next .I64 && first == number 5 .I64 && zero == codes.ok &&
    x.pool.seed == seed && x.pool.now == max 10 next && x.pool.spent == 10 &&
    x.pool.current.id == 1 && x.pool.rest.isEmpty && (x.stack 1).isNone
  | _,_ => false

private def replay {C : Type} (cur : Raw.Cursor C) (p : Program) (a : HostBox.Request obs)
    (out : Output obs) (next : Nat) (status : Int) : IO Unit := do
  let some rs := transcript p a out | fail "transcript"
  let [.other,.other,.steady x,.other,.other,.sleep true 5 z,.steady y,.other,.other,.other] := rs |
    fail "clock sites"
  unless x == 5 && y == next && z == status do fail "wrong clock arguments"
  let actual := launch cur p a codes seed
  if status != 0 then
    unless actual.isNone && (forecast codes {} rs).isNone do fail "incompatible wake"
    return
  let some meter := forecast codes {} rs | fail "compatible forecast"
  let some got := actual | fail "compatible wake"
  let before := Network.initial cur p a.fid seed
  let replayed := Network.run cur p a.budget codes before got.answers
  let predicted := Network.run cur p a.budget codes before (answers unit out.value rs out.choices)
  unless meter.now == max 10 next && terminalOK got.state out.value next &&
      terminalOK replayed out.value next && terminalOK predicted out.value next &&
      snapshot got.data == snapshot out.memory &&
      got.history.map snapshot == out.history.map snapshot do fail "mixed replay"
  for bad in [{a with fuel := 9},{a with budget := ⟨9,1⟩},{a with budget := ⟨10,0⟩}] do
    unless (launch cur p bad codes seed).isNone do fail "short resource bound"

def main (args : List String) : IO Unit := do
  let root::_ := args | fail "provide Windows Core directory"
  let (bytes,p) ← fixture root
  let some fid := p.entry | fail "test entry"
  for a in [false,true] do
    for b in [false,true] do
      for next in [3,7,15] do
        for status in ([0,-22] : List Int) do
          let req := request fid next status a b
          let .success out := HostReserve.enter p req | fail "allocating interpreter"
          let ask := !a || next > 5
          let grow := b && ask
          let issued := a.toNat + grow.toNat
          let cap := if grow then (if a then max 10 next else next) else if a then 5 else 0
          let id := if issued == 0 then none else some issued
          let store := out.memory.host.calls.live.store
          unless out.value == .node (.vec id cap) [] && out.memory.next == 20+ask.toNat &&
              out.memory.stock == List.range' (1+issued) (10-issued) &&
              store.retired == (if issued == 2 then [1] else []) &&
              store.locals[4]? == some (bit a) && store.locals[7]? == some (bit (!ask || b)) &&
              store.locals[8]? == some (number status .I64) &&
              out.memory.host.world.history == [.time,.time,.time] do fail "allocation and timer accounting"
          if a && b && next == 15 && status == 0 then
            let .success decoded := HostReserve.entry bytes req | fail "original byte entry"
            unless snapshot decoded.memory == snapshot out.memory && decoded.value == out.value do
              fail "byte result mismatch"
          replay Raw.machine p req out next status
          replay Raw.source p req out next status
  IO.println "24 clock and reservation replays matched both scheduler cursors."
  IO.println "24 incompatible wakes, 72 short budgets and a truncated caller were refused."
