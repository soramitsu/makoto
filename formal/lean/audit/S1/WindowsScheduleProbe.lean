import WindowsSchedulePacket

/-! Insert a genuine TaskYield between the successful switch and join.
    The typed replay of this same Core supplies both answer streams.
    Neither stream specifies which task gets the next turn. -/
open Makoto.S1 Schema Cooperative Network Raw.Full Typed
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def budget : Raw.Budget := ⟨256,8⟩
private def codes : Codes Raw.Full.Value := ⟨unit,bit true,bit false⟩
private def sizes : Fork.Sizes := ⟨0,0,0,128,4⟩
private def span := Span.mk 0 0 0
private def word : Schema.Ty := .Int .U16
private def lit (n : Nat) : Spec := ⟨.Int (toString n),word,span⟩
private def prop (k : SpecKind) : Spec := ⟨k,.Bool,span⟩
private def rel (op : SpecBinOp) (x y : Spec) := prop (.Binary op x y)
private def clause (s : Spec) : Clause := ⟨s,.Inline,span⟩
private def arg : Spec := ⟨.Local 0,word,span⟩
private def oldArg : Spec := ⟨.Old arg,word,span⟩
private def result : Spec := ⟨.Result,word,span⟩

private def claims : List Clause :=
  let wrapped : Spec := ⟨.Machine .AddWrap .U16 [oldArg,lit 17],word,span⟩
  [clause (rel .Eq result arg),clause (rel .Eq arg wrapped)]

private def make (label : String) (types : List Schema.Ty) (mode : ParamMode)
    (effects : List Schema.Effect) (body : Option Raw.Block) : Func :=
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  ⟨⟨"main",label⟩,false,false,false,false,[],[⟨0,mode⟩],word,locals,
    [],[],none,[],effects,body,none,false,span⟩

private def bytes (p : Program) (op : SyncOp := .TaskYield) (recover := false) : IO (List UInt8) := do
  let task := Schema.Ty.Task word
  let joinFn := {make "join" [task] .Value [.Thread] none with
    name := ⟨"@builtin","task_join"⟩,intrinsic := some (.Sync .TaskJoin)}
  let pause := {joinFn with
    name := ⟨"@builtin","task_yield"⟩,intrinsic := some (.Sync op),locals := [],params := [],ret := .Unit}
  let good : Raw.Block := [
    ⟨.Call none (.Fn (p.fns.length+1)) [] [],2,span⟩,
    ⟨.Call (some 3) (.Fn p.fns.length) [.Value (.Move 2)] [],3,span⟩,
    ⟨.Let 4 (.Binary .AddWrap (.Copy 3) (.Const (.Int "17" .U16))),4,span⟩,
    ⟨.Assign ⟨0,[]⟩ (.Copy 4),5,span⟩,⟨.Return (some (.Copy 0)),6,span⟩]
  let bad : Raw.Block := if recover then [
    ⟨.Let 4 (.Binary .AddWrap (.Copy 0) (.Const (.Int "17" .U16))),7,span⟩,
    ⟨.Assign ⟨0,[]⟩ (.Copy 4),8,span⟩,⟨.Return (some (.Copy 0)),9,span⟩]
    else [⟨.Return (some (.Copy 0)),7,span⟩]
  let body : Raw.Block := [⟨.Spawn 1 10 [.Copy 0],0,span⟩,
    ⟨.Switch (.Move 1) [⟨.Bind 1 [some 2],good⟩,⟨.None,bad⟩],1,span⟩]
  let parent := {make "add" [word,.Option task,task,word,word] .RefMut
    [.Thread,.Alloc] (some body) with ensures := claims}
  let q := {p with fns := p.fns ++ [joinFn,pause,parent],entry := some (p.fns.length+2)}
  let some (size,bits) := Windows.CoreBytes.encode 256 (Schema.encode q) | fail "encoding"
  return (List.range size).map fun i => (bits >>> (8*i)).toUInt8

private abbrev Tape := List (Network.Answer Raw.Full.Value)

private def caller (r : Fork.JoinResults) : Tape :=
  Fork.request true :: Fork.yesArm :: Typed.encode unit {} :: Fork.consume 2 ::
    supply unit r.parent.value r.parent.choices

private def worker (r : Fork.JoinResults) : Tape :=
  supply unit r.worker.value r.worker.choices

private def turns (r : Fork.JoinResults) (early : Bool) : List Nat :=
  let n := if early then 3 else 4
  List.replicate n 1 ++ List.replicate (worker r).length 2 ++
    List.replicate ((caller r).length - n) 1

private def observed {C : Type} (s : Network.System C Raw.Full.Value)
    (r : Fork.JoinResults) : Bool :=
  match s.pool.stop,s.pool.log with
  | .returned v,[(1,.data received),(1,.unit),(1,.handle (some 2))] =>
    v == r.parent.value && received == r.worker.value && s.pool.spent == r.parent.state.ticks &&
    s.pool.next == 3 && s.pool.rest.isEmpty && (s.stack 1).isNone && (s.stack 2).isNone
  | _,_ => false

private def seeded (p : Program) (fid : Nat) (seed : Seed) (c : Codes Raw.Full.Value)
    (tapes : Explore.Tapes Raw.Full.Value) (fuel : Nat) :
    IO (Network.System Raw.Window Raw.Full.Value × List Nat) := do
  let mut s := Network.initial Raw.machine p fid seed (V := Raw.Full.Value)
  let mut replies := tapes
  let mut seen := []
  for _ in [:fuel] do
    let .live := s.pool.stop | break
    let i := s.pool.current.id
    let a :: _ := replies i | fail "missing answer"
    replies := Explore.consume replies i
    seen := i :: seen
    s := tick Raw.machine p budget c s a
  return (s,seen.reverse)

private def streams (x y : Tape) (i : Nat) : Tape :=
  if i == 1 then x else if i == 2 then y else []

private def trial (p : Program) (fid : Nat) (r : Fork.JoinResults)
    (seed : Seed) (early : Bool) : IO Unit := do
  let (s,order) ← seeded p fid seed codes (streams (caller r) (worker r)) (turns r early).length
  unless order == turns r early do fail s!"seed {seed.toNat} order {order}"
  unless observed s r do fail "wrong delivery or result"

private def alternatives (bs : List UInt8) (r : Fork.JoinResults) (cuts : Bool) : IO Unit := do
  let x := caller r
  let y := worker r
  let fuel := x.length + y.length
  let check := Explore.verify bs 64 budget codes
  let some [a,b] := check fuel (streams x y) | fail "expected two complete orders"
  for leaf in [a,b] do
    unless observed leaf.state r && (leaf.rest 1).isEmpty && (leaf.rest 2).isEmpty do
      fail "incomplete replay or changed delivery"
  for early in [true,false] do
    unless a.order == turns r early || b.order == turns r early do fail "missing worker order"
  if cuts then
    if (check (fuel-1) (streams x y)).isSome then fail "missing final tick"
    if (check fuel (streams x.dropLast y)).isSome then fail "missing parent return"
    if (check fuel (streams x y.dropLast)).isSome then fail "missing worker return"

/-- A detached worker unparks its parent twice without yielding. If the
    parent is not parked yet, the second permit coalesces with the first.
    Otherwise the first unpark wakes it and the second leaves a permit.
    This exercises cooperative control only, with explicit dynamic operands. -/
private def parkBytes (deadline : Nat) : IO (List UInt8) := do
  let u64 := Schema.Ty.Int .U64
  let i64 := Schema.Ty.Int .I64
  let task := Schema.Ty.Task .Unit
  let intrinsic (name : String) (op : SyncOp) (ts : List Schema.Ty) (ret : Schema.Ty) :=
    {make name ts .Value [.Thread] none with
      name := ⟨"@builtin",name⟩,params := if ts.isEmpty then [] else [⟨0,.Value⟩],
      ret,intrinsic := some (.Sync op)}
  let arg64 (n : Nat) := Arg.Value (.Const (.Int (toString n) .U64))
  let ret : Stmt := ⟨.Return none,8,span⟩
  let yes : Raw.Block := [
    ⟨.Call none (.Fn 2) [.Value (.Move 1)] [],2,span⟩,
    ⟨.Call none (.Fn 3) [] [],3,span⟩,
    ⟨.Call (some 2) (.Fn 4) [arg64 never] [],4,span⟩,
    ⟨.Call (some 3) (.Fn 4) [arg64 deadline] [],5,span⟩,ret]
  let body : Raw.Block := [⟨.Spawn 0 1 [],0,span⟩,
    ⟨.Switch (.Move 0) [⟨.Bind 1 [some 1],yes⟩,⟨.None,[ret]⟩],1,span⟩]
  let parent := {make "main" [.Option task,task,i64,i64] .Value [.Thread,.Alloc] (some body)
    with params := [],ret := .Unit}
  let signal := StmtKind.Call none (.Fn 5) [arg64 1] []
  let child := {make "worker" [] .Value [.Thread]
      (some [⟨signal,6,span⟩,⟨signal,7,span⟩,ret]) with params := [],ret := .Unit}
  let p : Program := ⟨"permit",["src/main.mkt"],[],[],[],[],[parent,child,
    intrinsic "task_detach" .TaskDetach [task] .Unit,intrinsic "task_yield" .TaskYield [] .Unit,
    intrinsic "task_park" .TaskPark [u64] i64,intrinsic "task_unpark" .TaskUnpark [u64] .Unit],
    [],some 0⟩
  let some (size,bits) := Windows.CoreBytes.encode 256 (Schema.encode p) | fail "park encoding"
  return (List.range size).map fun i => (bits >>> (8*i)).toUInt8

private def coalesced : IO Unit := do
  let c : Codes Raw.Full.Value := ⟨number 0 .I64,number (-1) .I64,number (-2) .I64⟩
  let answer := Typed.encode unit {}
  let tapes (d : Nat) := streams
    [Fork.request true,Fork.yesArm,Fork.consume 2,answer,Fork.consume never,Fork.consume d,answer]
    [Fork.consume 1,Fork.consume 1,answer]
  let bs ← parkBytes never
  let some p := Registry.check bs 64 0 | fail "park program"
  let (early,first) ← seeded p 0 0 c (tapes never) 10
  let (late,second) ← seeded p 0 2 c (tapes never) 10
  let .deadlock := early.pool.stop | fail "expected coalesced permits"
  let [j] := early.pool.rest | fail "expected lone parked parent"
  unless first == [1,1,1,1,2,2,2,1,1] && j.status.id == 1 &&
      j.status.wait == .park none && !j.status.permit do fail "wrong deadlock"
  let .returned v := late.pool.stop | fail "wake and permit"
  unless second == [1,1,1,1,1,2,2,2,1,1] && v == unit do fail "wrong return"
  if (Explore.verify bs 64 budget c 10 (tapes never)).isSome then fail "discarded deadlock"
  let timed ← parkBytes 0
  let some [_,_] := Explore.verify timed 64 budget c 10 (tapes 0) | fail "timed second park"

private def obs : HostBox.Obs := fun _ _ => []

private def original (bs : List UInt8) : IO Unit := do
  let some (p,_,_,fid,_) := Goal.Carriers.Live.windows bs | fail "goal packet"
  unless fid == 5 do fail "original Codec entry"
  let b : Raw.Budget := ⟨8192,64⟩
  let req : HostBox.Request obs :=
    ⟨fid,[],b,HostReserve.VC.Bound.threshold b,fun _ => true,17,
      fun _ a => Host.fallback obs a.call a.initial,Effects.World.finite [],Calls.noInput⟩
  let .success out := HostReserve.enter p req | fail "entry"
  let xs := supply unit out.value out.choices
  let tapes (i : Nat) := if i == 1 then xs else []
  let some [leaf] := Explore.verify bs 64 b codes xs.length tapes | fail "replay"
  let .returned v := leaf.state.pool.stop | fail "exit"
  unless v == out.value && leaf.state.pool.spent == out.state.ticks &&
      leaf.order == List.replicate xs.length 1 && (leaf.rest 1).isEmpty do fail "entry mismatch"
  unless xs.length == 45 do fail "Codec ticks"
  if (Explore.verify bs 64 b codes (xs.length-1) tapes).isSome then fail "short Codec replay"

def main (args : List String) : IO Unit := do
  let file ← match args with
    | [root] => pure (if root.endsWith "codec.json" then System.FilePath.mk root
                      else System.FilePath.mk root / "codec.json")
    | paths => do
      let [codec] := paths.filter (·.endsWith "codec.json") | fail "provide one Codec input"
      pure (System.FilePath.mk codec)
  let released := (← IO.FS.readBinFile file).data.toList
  original released
  let some p := Raw.decode released | fail "Codec"
  let some helper := p.fns[10]? | fail "round trip"
  unless p.package == "codec" && helper.name.name == "round_trip" do fail "wrong input"
  let bs ← bytes p
  let common ← bytes p .TaskYield true
  let some (decoded,_) := Goal.WindowsMeaning.Execution.check common [13] | fail "task contracts"
  unless decoded.entry == some 13 &&
      HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.remaining decoded == some [13] do
    fail "pending task entry"
  for n in [0,17,65518,65519,65535] do
    let some (q,fid,r) := Fork.verifyYield bs 64 budget [number n .U16] Calls.noInput sizes |
      fail s!"yielded Core {n}"
    unless r.worker.value == number n .U16 && r.parent.value == number ((n+17)%65536) .U16 &&
        r.parent.memory.live.store.locals[0]? == some r.parent.value do fail "typed result"
    trial q fid r 0 true
    trial q fid r 2 false
    alternatives bs r (n == 65535)
    let inputs := [number n .U16]
    let fuel := (caller r).length + (worker r).length
    let some (_,_,_,[_,_]) := Fork.verifySchedules bs 64 budget inputs Calls.noInput sizes codes fuel |
      fail "two grants"
    let check := fun data => Fork.verifyAll data 64 budget inputs Calls.noInput sizes codes
    let some (_,_,yes,no,[_,_]) := check common fuel 4 | fail "grant and recovery"
    unless yes.parent.value == r.parent.value && no.out.value == r.parent.value &&
        no.out.memory.live.store.locals[0]? == some r.parent.value do fail "recovery postcondition"
    if (check bs fuel 4).isSome then fail "unchanged fallback"
    if (check common (fuel-1) 4).isSome then fail "incomplete grant"
    if (check common fuel 0).isSome then fail "incomplete fallback"
  let input := [number 65535 .U16]
  let altered ← bytes p .TaskPark
  if (Fork.verifyYield altered 64 budget input Calls.noInput sizes).isSome then
    fail "park in place of yield"
  if (Fork.verifyYield bs 64 budget input Calls.noInput {sizes with beforeJoin := 1}).isSome then
    fail "unexpected ordinary step"
  coalesced
  IO.println "Two orders at five Codec inputs matched ten seeded runs, exact logs and caller results."
  IO.println "Rejected short fuel, missing parent and worker returns, a changed yield and an extra caller step."
  IO.println "Rejected one deadlocking order despite a successful sibling. Both orders passed with a deadline."
  IO.println "Five contracts held for both orders and launch failure. Rejected 15 bad fallbacks or short budgets."
