import HostHeapCallWhole
import DataBytes

/-! Check the original nest → wrap call, the inner box, return to nest,
    and its box and return. The step checks exercise both live frames and
    both ways to dispose of the inner box, including its retirement if
    the outer allocation fails. -/
open Makoto.S1 Schema Raw Full HostLive HostReserve
set_option autoImplicit false
set_option maxRecDepth 4096

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def observe : HostBox.Obs := fun _ _ => []
private def stock := [71,83,97]

private def validate (p : Schema.Program) (f : Func) (edge : StmtKind) (rest : Block) : Bool :=
  Calls.declared p f && match StaticBox.check p f (Static.begin f) edge with
    | none => false
    | some u => StaticBox.tail p f u rest

private def boot (p : Schema.Program) (f : Func) (id : Nat) (n : Int) (depth : Nat) :
    IO (HostBox.Memory observe) := do
  let some s := Calls.prepare p f [number n .I64] | failCase "prepare"
  let calls := Calls.boot f id s ⟨30,depth⟩ Calls.noInput
  unless Calls.shape p calls && (Calls.engine.books calls).isEmpty && s.tickets.isEmpty do
    failCase "entry frame"
  return ⟨⟨calls,Effects.World.finite [],fun _ a => Host.fallback observe a.call a.initial⟩,
    9,stock⟩

private def effect (p : Schema.Program) (o : HostBox.Oracle) (s : HostBox.Memory observe)
    (k : StmtKind) (result : Option Full.Value := none) : IO (HostBox.Memory observe) := do
  let .ok d := HostReserve.perform o p s k | failCase "effect"
  unless d.result == result && Calls.shape p d.data.host.calls &&
      d.data.host.calls.live.store.tickets.isEmpty && d.data.host.world.history.isEmpty do
    failCase "result/shape/tickets/world"
  return d.data

private def packed (id : Nat) (x : Full.Value) : Full.Value :=
  .node .some [.node (.box id) [x]]

private def run (p : Schema.Program) (f : Func) (fid gid : Nat)
    (edge boxRet outer outRet inner : StmtKind) (n : Int) (one two : Bool) : IO Unit := do
  let s ← boot p f fid n 2
  let oracle : HostBox.Oracle := fun i => if i == 9 then one else i == 10 && two
  let c ← effect p oracle s edge
  unless c.host.calls.live.fid == gid && c.host.calls.saved.length == 1 &&
      c.host.calls.room == 0 && c.next == 9 && c.stock == stock do failCase "suspend"
  let d ← effect p oracle c inner
  let x := if one then packed 71 (number n .I64) else Value.node .none []
  unless d.host.calls.live.store.locals[1]? == some x && d.next == 10 &&
      d.stock == stock.drop one.toNat do failCase "allocation"
  let e ← effect p oracle d boxRet
  unless e.host.calls.live.fid == fid && e.host.calls.saved.isEmpty &&
      e.host.calls.room == 1 && e.next == d.next && e.stock == d.stock &&
      e.host.calls.live.store.locals[1]? == some x do failCase "resume"
  let r ← effect p oracle e outer
  let y := if two then packed (if one then 83 else 71) x else Value.node .none []
  unless r.next == 11 && r.stock == stock.drop (one.toNat + two.toNat) &&
      r.host.calls.live.store.locals[2]? == some y do failCase "second allocation"
  let home ← effect p oracle r outRet (some y)
  unless home.next == 11 && home.stock == r.stock && Calls.finish p home.host.calls y &&
      home.host.calls.live.store.retired == (if one && !two then [71] else []) do
    failCase "finish"

private def bytesRun (bs : List UInt8) (fid : Nat) (n : Int) (one two : Bool) : IO Unit := do
  let a : HostBox.Request observe :=
    ⟨fid,[number n .I64],⟨5,2⟩,5,(fun i => if i == 9 then one else i == 10 && two),9,
      (fun _ site => Host.fallback observe site.call site.initial),Effects.World.finite [],Calls.noInput⟩
  let .success out := HostReserve.entry bs a | failCase "byte entry"
  let x := if one then packed 1 (number n .I64) else Value.node .none []
  let y := if two then packed (1+one.toNat) x else Value.node .none []
  let used := one.toNat + two.toNat
  unless out.state.ticks == 5 && out.history.length == 5 && out.state.saved.isEmpty &&
      out.memory.host.calls.saved.isEmpty && out.memory.host.calls.room == 1 &&
      out.memory.next == 11 && out.memory.stock == List.range' (1+used) (5-used) &&
      out.memory.host.calls.live.store.retired == (if one && !two then [1] else []) &&
      out.value == y do failCase "byte answer"
  for small in [{a with budget := ⟨4,2⟩},{a with budget := ⟨5,1⟩},{a with fuel := 4}] do
    let .rejected .limit _ _ := HostReserve.entry bs small | failCase "short budget"

def main (args : List String) : IO Unit := do
  let [path] := args | failCase "expected heapchecks Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := decodeAll bs | failCase "decode"
  let find := fun (name : String) => p.fns.zipIdx.find? fun (f,_) =>
    f.name.modName == "main" && f.name.name == name
  let some (f,fid) := find "nest" | failCase "nest"
  let some (g,gid) := find "wrap" | failCase "wrap"
  let some [edge,outer,outRet] := f.body | failCase "caller"
  let some [inner,boxRet] := g.body | failCase "child"
  let .Call (some 1) (.Fn target) [.Value (.Copy 0)] [] := edge.kind | failCase "call"
  let some (1,i,.Copy 0) := BoxOracle.select inner.kind | failCase "child allocation"
  let some (2,_,.Move 1) := BoxOracle.select outer.kind | failCase "caller allocation"
  let rest := [outer,outRet]
  unless target == gid && StaticBox.accepts p f && validate p f edge.kind rest do failCase "static acceptance"
  let change := fun (g' : Func) => {p with fns := p.fns.set gid g'}
  let child := fun (a b : StmtKind) => change {g with
    body := some [{inner with kind := a},{boxRet with kind := b}]}
  let controls := [
    validate p f (.Call (some 1) (.Fn gid) [] []) rest,
    validate p f (.Call (some 1) (.Fn gid) [.Mut ⟨0,[]⟩] []) rest,
    validate p f (.Call (some 1) (.Fn i) [.Value (.Copy 0)] []) rest,
    validate p f (.Call (some 2) (.Fn gid) [.Value (.Copy 0)] []) rest,
    validate (change {g with effects := []}) f edge.kind rest,
    validate (change {g with body := none}) f edge.kind rest,
    validate (change {g with body := some [inner,inner,boxRet]}) f edge.kind rest,
    validate (child (StaticBox.call 1 i (.Move 1)) boxRet.kind) f edge.kind rest,
    validate (child inner.kind (.Return (some (.Copy 0)))) f edge.kind rest,
    validate p f edge.kind [outer,{outRet with kind := .Return none}],
    validate p f edge.kind [inner,outRet],
    validate p f edge.kind [outer]]
  for (passed,idx) in controls.zipIdx do
    if passed then failCase s!"unchecked mutation {idx}"
  let small ← boot p f fid 41 1
  let .error .limit := HostReserve.perform (fun _ => true) p small edge.kind
    | failCase "depth"
  let first ← boot p f fid 41 2
  let c ← effect p (fun _ => true) first edge.kind
  let .error .invalid := HostReserve.perform (fun _ => true) p {c with stock := []} inner.kind
    | failCase "exhausted identities"
  let ns : List Int := [-9223372036854775808,-1,0,41,9223372036854775807]
  for n in ns do
    for one in [false,true] do
      for two in [false,true] do
        bytesRun bs fid n one two
        run p f fid gid edge.kind boxRet.kind outer.kind outRet.kind inner.kind n one two
  IO.println s!"heap static {fid}->{gid} caller+callee {ns.length} inputs {ns.length*4} paths {controls.length} mutations depth+stock 20 byte runs 60 limits"
