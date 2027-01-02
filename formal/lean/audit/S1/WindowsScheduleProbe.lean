import WindowsPausesGoals
import WindowsPausesRunsExact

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

private def bytes (p : Program) (op : SyncOp := .TaskYield) (recover := false)
    (k : Nat := 1) : IO (List UInt8) := do
  let task := Schema.Ty.Task word
  let joinFn := {make "join" [task] .Value [.Thread] none with
    name := ⟨"@builtin","task_join"⟩,intrinsic := some (.Sync .TaskJoin)}
  let pause := {joinFn with
    name := ⟨"@builtin","task_yield"⟩,intrinsic := some (.Sync op),locals := [],params := [],ret := .Unit}
  let yields : Raw.Block := (List.range k).map fun j =>
    ⟨.Call none (.Fn (p.fns.length+1)) [] [],j+2,span⟩
  let good : Raw.Block := yields ++ [
    ⟨.Call (some 3) (.Fn p.fns.length) [.Value (.Move 2)] [],k+2,span⟩,
    ⟨.Let 4 (.Binary .AddWrap (.Copy 3) (.Const (.Int "17" .U16))),k+3,span⟩,
    ⟨.Assign ⟨0,[]⟩ (.Copy 4),k+4,span⟩,⟨.Return (some (.Copy 0)),k+5,span⟩]
  let bad : Raw.Block := if recover then [
    ⟨.Let 4 (.Binary .AddWrap (.Copy 0) (.Const (.Int "17" .U16))),k+6,span⟩,
    ⟨.Assign ⟨0,[]⟩ (.Copy 4),k+7,span⟩,⟨.Return (some (.Copy 0)),k+8,span⟩]
    else [⟨.Return (some (.Copy 0)),k+6,span⟩]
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

private def test (p : Program) (f : Func) (args : List Raw.Full.Value)
    (t : Store) (v : Raw.Full.Value) (site : Nat) (n : Int) : IO Unit := do
  let check := Fork.Invocation.emit p
  let some [first,second] := check f args t v site | fail "emit"
  let new := Goal.Term.int ((n+17)%65536)
  let wrap := Goal.Term.bin .mod (.bin .add (.int n) (.int 17)) (.int 65536)
  for g in [first,second] do
    unless g.site == some site && g.cls == .postcondition && g.binders.isEmpty && g.hyps.isEmpty do
      fail "class"
  unless decide (first.claim = .bin .eq new new ∧ second.claim = .bin .eq new wrap) do
    fail "wrong original terms"
  unless Fork.Post.clauses p f args t v do fail "scalar truth"
  let wrong := number n .U16
  let some [bad,stable] := check f args t wrong site | fail "did not emit false clause"
  unless decide (bad.claim = .bin .eq (.int n) new ∧ stable.claim = second.claim) &&
      !Fork.Post.clauses p f args t wrong do fail "wrong result"
  let some [a,b,c,d] := check {f with ensures := f.ensures.reverse ++ f.ensures} args t v site |
    fail "duplicate"
  unless decide (a.claim = second.claim ∧ b.claim = first.claim ∧
      c.claim = first.claim ∧ d.claim = second.claim) do fail "order"
  for cs in [[],[clause (prop (.Forall [⟨0,"i",.Bool,none⟩] (prop (.Bool true))))],
      [⟨rel .Eq result arg,.Refinement,span⟩],[clause (lit 1)]] do
    if (check {f with ensures := cs} args t v site).isSome then fail "unsupported"

section
open Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Coverage.Transcript

private def checkEntry (bs invalid : List UInt8) (n fuel : Nat) : IO Unit := do
  let args := [number n .U16]
  let q : Fork.Invocation.Request := ⟨64,budget,args,Calls.noInput,sizes,codes,fuel,4⟩
  let some a := Fork.Invocation.translate bs q | fail "task translation"
  let some f := a.core.fns[a.entry]? | fail "task body"
  let t := a.table
  unless a.entry == 13 && t.functions.map Prod.fst == [5,6,7,8,9,10] &&
      (published t).length == 52 && (extra t).length == 1 &&
      t.specs.length == 2 && t.lemmas.length == 2 && t.examples.length == 6 do
    fail "ordinary rows"
  let ends := a.leaves.map (·.bits)
  unless ends.length == 3 && ends.count [true] == 2 && ends.count [false] == 1 do
    fail "task coverage"
  test a.core f args a.yes.parent.memory.live.store a.yes.parent.value 6 n
  test a.core f args a.no.out.memory.live.store a.no.out.value 9 n
  let [g,h] := a.grant | fail "grant obligations"
  let [u,v] := a.refusal | fail "refusal obligations"
  unless g.site == some 6 && h.site == some 6 && u.site == some 9 && v.site == some 9 do
    fail "return sites"
  let verify := Fork.Invocation.verify bs q
  unless (verify a.grant a.refusal).isSome do fail "replay"
  for seed in ([0,2] : List Seed) do
    for grant in [true,false] do
      let tape := Fork.Invocation.script a.yes a.no
      let more := fun i => if i == 27 then grant else !grant
      let some z := Draws.play Raw.machine a.core budget codes fuel tape
          (Network.initial Raw.machine a.core a.entry seed) more 27 | fail "allocation"
      let some w := Draws.play Raw.source a.core budget codes fuel tape
          (Network.initial Raw.source a.core a.entry seed) (fun _ => grant) 9 | fail "source"
      let .returned x := z.state.pool.stop | fail "task exit"
      let .returned y := w.state.pool.stop | fail "source exit"
      unless z.bits == [grant] && w.bits == z.bits && z.order == w.order &&
          x == y && x == number ((n+17)%65536) .U16 && Fork.Invocation.observed a.yes a.no z do
        fail "task result"
  if n == 65535 then
    for (xs,ys) in [([h,g],[u,v]),([g,h],[u]),([g,h],[u,u,v]),([u,v],[g,h]),
        ([{g with site := some 9},h],[u,v])] do
      if (verify xs ys).isSome then fail "changed obligations"
    let some bad := Fork.Invocation.translate invalid q | fail "missing false obligations"
    unless bad.grant.length == 2 && bad.refusal.length == 2 &&
        Fork.Post.clauses bad.core bad.no.caller args bad.yes.parent.memory.live.store bad.yes.parent.value &&
        !Fork.Post.clauses bad.core bad.no.caller args bad.no.out.memory.live.store bad.no.out.value do
      fail "wrong false branch"
    if (Fork.Invocation.verify invalid q bad.grant bad.refusal).isSome then fail "false recovery"
    for short in [{q with fuel := fuel-1},{q with deniedFuel := 0}] do
      if (Fork.Invocation.translate bs short).isSome then fail "truncated invocation"

end

private def repeated (p : Program) (k : Nat) (inputs : List Nat) : IO Unit := do
  let common ← bytes p .TaskYield true k
  let some d := Fork.Domain.prepare common 64 65536 | fail "task domain"
  unless d.inputs.length == 65536 do fail "missing argument"
  for n in inputs do
    let q : Fork.Invocation.Request := ⟨64,budget,[number n .U16],Calls.noInput,sizes,codes,128,4⟩
    let some a := Fork.Pauses.row k d q | fail "missing task result"
    unless Fork.Invocation.accepts q a && a.yes.worker.value == number n .U16 &&
        a.yes.parent.value == number ((n+17)%65536) .U16 &&
        a.no.out.value == a.yes.parent.value && a.leaves.length == k+2 do
      fail s!"wrong result or schedule count at {n}"
    if n % 4096 == 0 || n == 65535 || n == 65519 then
      unless (Fork.Pauses.verify k common q a.grant a.refusal).isSome &&
        (Fork.Pauses.exactOrders k common q [0,2,6]).isSome do fail "evidence"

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
  if args.head? == some "--direct-join" || args.head? == some "--two-yields" then
    let k := if args.head? == some "--direct-join" then 0 else 2
    repeated p k (List.range 65536)
    IO.println s!"Matched 65,536 wrapping sums at {k} yields and {65536*(k+2)} terminal schedules."
    return
  for k in [0,2] do repeated p k [0,17,65518,65519,65535]
  let bs ← bytes p
  let common ← bytes p .TaskYield true
  if args.head? == some "--all-inputs" then
    let q : Fork.Invocation.Request := ⟨64,budget,[],Calls.noInput,sizes,codes,128,4⟩
    if (Fork.Domain.prepare common 64 65535).isSome then fail "short cap"
    let some k := Fork.Domain.check common q 65536 | fail "full task domain"
    unless k.inputs.length == 65536 && k.entry == 13 && Fork.Stdin.quiet k.core do
      fail "coverage"
    IO.println "Checked both task returns at all 65,536 U16 inputs."
    return
  if args.head? == some "--all-results" then
    let q : Fork.Invocation.Request := ⟨64,budget,[],Calls.noInput,sizes,codes,128,4⟩
    let some k := Fork.Domain.prepare common 64 65536 | fail "task domain"
    for n in [0:65536] do
      let xs := [number n .U16]
      let some a := Fork.Domain.row k q xs | fail "missing task result"
      unless Fork.Invocation.accepts {q with args := xs} a &&
          a.yes.parent.value == number ((n+17)%65536) .U16 &&
          a.no.out.value == a.yes.parent.value && a.leaves.length == 3 do
        fail s!"wrong result or schedule count at {n}"
    IO.println "Matched 65,536 wrapping sums on both paths and 196,608 terminal schedules."
    return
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
    checkEntry common bs n.toNat fuel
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
  IO.println "Checked 52 ordinary public claims and 20 ordered postconditions for five yielded Codec inputs."
  IO.println "Matched 20 allocation replays on both cursors. Rejected five changed lists and a false recovery."
