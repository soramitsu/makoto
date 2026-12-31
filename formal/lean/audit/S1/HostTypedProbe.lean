import HostTypedExecute

/-! Replay successful typed calls on both scheduler cursors. Recompute
    the data effect at each reached instruction. Use a unit payload
    until the outer return actually supplies its result. -/
open Makoto.S1 Schema Cooperative Network Raw.Full
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def source (root name : String) : IO Program := do
  let bs := (← IO.FS.readBinFile (System.FilePath.mk root / (name ++ ".json"))).data.toList
  let some p := Raw.decode bs | fail s!"decode {name}"
  return p

private def array (nums : List Int) (width : IntTy := .U8) : Value :=
  .node .array (nums.map (number · width))

private def b : Raw.Budget := ⟨512,32⟩

private def codes : Codes Value := ⟨unit,bit false,bit true⟩

private def same (a b : Raw.Advice) :=
  (a.condition,a.arm,a.valid,a.failed,a.moreTasks,a.switches,a.folded) ==
  (b.condition,b.arm,b.valid,b.failed,b.moreTasks,b.switches,b.folded)

private def singleton {C : Type} (s : Network.System C Value) (seed : Seed) (ticks : Nat) :=
  let x := s.pool
  let m := x.current
  m.id == 1 && m.wait == .ready && m.wake.isNone && !m.permit && !m.cancelled &&
    !m.detached && m.result.isNone && x.rest.isEmpty && x.seed == seed && x.now == 0 &&
    x.spent == ticks && x.next == 2 && x.newCell == 1 && x.locks.isEmpty && x.log.isEmpty &&
    (List.range 3).all (fun i => (x.cells i).isNone && (i == 1 || (s.stack i).isNone))

private def delivered {C : Type} (s : Network.System C Value) (seed : Seed)
    (ticks : Nat) (v : Value) : Bool :=
  match s.pool.stop with
  | .returned actual => actual == v && singleton s seed ticks && (s.stack 1).isNone
  | _ => false

private structure Sample where
  index : Nat
  args : List Value
  expected : Value
  input : Calls.Oracle := Calls.noInput
  reads : Nat := 0

private def snapshot (m : Calls.State) :=
  let act := fun (a : Calls.Act) =>
    (a.fid,a.views,a.back,a.dst,a.store.locals,a.store.retired,a.store.tickets)
  (act m.live,m.saved.map act,m.room,(List.range 6).map m.input)

private def replay {C : Type} (cur : Raw.Cursor C) (p : Program) (t : Sample)
    (out : Calls.Good) (seed : Seed) : IO Unit := do
  let i := t.index
  let tag := s!"{p.package}/{i}"
  let some f := p.fns[i]? | fail s!"{tag} entry"
  let some store := Calls.prepare p f t.args | fail s!"{tag} store"
  let start : Network.System C Value := initial cur p i seed
  let init := Calls.boot f i store b t.input
  let n := out.choices.length
  let some play := Typed.play cur Calls.engine p f b codes unit n start init |
    fail s!"{tag} playback"
  let short := {b with steps := out.state.ticks-1}
  unless (Typed.play cur Calls.engine p f short codes unit n start init).isNone &&
      (Typed.play cur Calls.engine p f b codes unit (n-1) start init).isNone &&
      play.history.map snapshot == out.history.map snapshot &&
      snapshot play.data == snapshot out.memory && play.answers.length == n &&
      delivered play.state seed out.state.ticks out.value do fail s!"{tag} playback mismatch"
  let turns := Typed.supply unit out.value out.choices
  let mut x := start
  let mut data := init
  for (a,k) in out.choices.zipIdx do
    let .live := x.pool.stop | fail s!"{tag} stopped before {k}"
    let some q := x.stack 1 | fail s!"{tag} lost task"
    unless singleton x seed q.ticks && q.live.fid == data.live.fid &&
        q.saved.map Raw.Frame.fid == data.saved.map Calls.Act.fid do fail s!"{tag} prefix {k}"
    let .ordinary := command cur p q | fail s!"{tag} scheduled service"
    let .ok d := effectAt cur Calls.engine p f data q.live.stack | fail s!"{tag} effect {k}"
    let last := k+1 == out.choices.length
    let e := Raw.step cur p b a q
    unless same a d.advice && !a.switches && !a.moreTasks &&
        d.result == (if last then some out.value else none) &&
        e.status == (if last then .returned else .running) do fail s!"{tag} advice {k}"
    let answer := Typed.encode (d.result.getD unit) a
    for stream in [play.answers,turns] do
      let some item := stream[k]? | fail s!"{tag} missing answer {k}"
      unless same item.localStep answer.localStep && item.value == answer.value &&
          !item.allocation && item.arg == 0 && item.replacement == answer.value do
        fail s!"{tag} noncausal answer {k}"
    data := d.data
    x := tick cur p b codes x answer
  let ticks := out.state.ticks
  let finalState := Network.run cur p b codes start turns
  unless delivered x seed ticks t.expected && delivered finalState seed ticks t.expected do
    fail s!"{tag} wrong value or accounting"
  let some last := turns.getLast? | fail s!"{tag} empty stream"
  let before := Network.run cur p b codes start turns.dropLast
  let .live := before.pool.stop | fail s!"{tag} premature return"
  let some q := before.stack 1 | fail s!"{tag} no return frame"
  unless q.saved.isEmpty && before.pool.spent+1 == ticks do fail s!"{tag} outer frame"
  let other := match out.value with
    | .node (.bit v) [] => bit (!v)
    | .node (.number n ty) [] => number (if n == 0 then 1 else 0) ty
    | _ => if out.value == unit then bit false else unit
  let forged := {last with value := other}
  let changed := Network.run cur p b codes start (turns.dropLast ++ [forged])
  unless delivered changed seed ticks other && !delivered changed seed ticks out.value &&
      delivered (tick cur p b codes finalState forged) seed ticks out.value do
    fail s!"{tag} forged return or stopped suffix"
  let short := Network.run cur p {b with steps := ticks-1} codes start turns
  let .fault .steps := short.pool.stop | fail s!"{tag} short step budget"
  unless short.pool.spent == ticks && (short.stack 1).isSome do fail s!"{tag} lost step fault"

private def exercise (p : Program) (t : Sample) : IO Nat := do
  let tag := s!"{p.package}/{t.index}"
  let .success out := Calls.enter p t.index t.args b 4096 t.input | fail s!"{tag} typed"
  let n := out.choices.length
  unless n == out.history.length && out.value == t.expected do fail s!"{tag} result"
  for j in [:6] do
    unless out.memory.input j == t.input (t.reads+j) do fail s!"{tag} input suffix"
  let .rejected .limit _ _ := Calls.enter p t.index t.args b (n-1) t.input | fail s!"{tag} fuel"
  let short := {b with steps := out.state.ticks-1}
  let .rejected .limit _ j := Calls.enter p t.index t.args short n t.input | fail s!"{tag} steps"
  unless j == out.state.ticks do fail s!"{tag} charge"
  let launch := fun budget => Typed.execute p t.index t.args budget n t.input codes 0
  let some result := launch b | fail s!"{tag} scheduler entry"
  unless delivered result.state 0 out.state.ticks out.value &&
      result.history.map snapshot == out.history.map snapshot &&
      (launch short).isNone && (launch {b with depth := 0}).isNone do
    fail s!"{tag} scheduler result"
  for seed in [0,0xffffffffffffffff] do
    replay Raw.source p t out seed
    replay Raw.machine p t out seed
  return n

private def fixed (i : Nat) (args : List Value) (v : Value) : Sample :=
  {index := i,args,expected := v}

private def two (x y : Option UInt8) (v : Int) : Sample :=
  {index := 6,args := [],expected := number v .U8,reads := 2,
   input := fun i => if i == 0 then x else if i == 1 then y else some (UInt8.ofNat (10+i))}

private def entryCases : List (String × List Sample) := [
  ("gate",[fixed 7 [] unit,fixed 8 [number 0 .U8] (bit false),
    fixed 8 [number 255 .U8] (bit true)]),
  ("files",[fixed 5 [number 37 .U8] (bit true),fixed 5 [number 38 .U8] (bit false)]),
  ("pair",[fixed 5 [array [2,0],array [11],number 1 .U8,number 9 .U8] (number 248 .U8),
    two none none 16,two (some 1) (some 9) 248,two none (some 255) 24,two (some 0) none 249]),
  ("codec",[fixed 5 [] unit,fixed 8 [number 261 .U16] (array [5,1]),
    fixed 9 [array [255,255]] (number 65535 .U16),
    fixed 10 [number 0 .U16] (number 0 .U16),
    fixed 10 [number 65535 .U16] (number 65535 .U16)]),
  ("divrem",[fixed 6 [] unit,
    fixed 9 [number (-2147483648) .I32,number (-1) .I32] (.node .none []),
    fixed 9 [number 57 .I32,number (-11) .I32] (.node .some [number (-5) .I32]),
    fixed 10 [number (-57) .I32,number 11 .I32] (.node .some [number (-2) .I32])]),
  ("octet",[fixed 6 [] (number 77 .U8),fixed 5 [number 255 .Usize] (number 0 .U8)]),
  ("mask",[fixed 5 [] (number 0 .U8)]),
  ("search",[fixed 6 [] (number 0 .U8),
    fixed 10 [array [0,10,20,30,40,50,60] .U32,number 30 .U32] (.node .some [number 3 .Usize]),
    fixed 10 [array [] .U32,number 0 .U32] (.node .none [])]),
  ("fill",[fixed 6 [] unit]),
  ("ledger",[fixed 5 [] (number 0 .U8)]),
  ("transfer",[fixed 6 [] unit]),
  ("workspace",[fixed 7 [] (number 36 .U8)])]

private def gateEdits (p : Program) : IO Nat := do
  let some f := p.fns[8]? | fail "gate::accepts"
  let some code := f.body | fail "acceptance body"
  let edit := fun (body : Raw.Block) => {p with fns := p.fns.set 8 {f with body := some body}}
  let stmt := fun (k : StmtKind) => Stmt.mk k 999 ⟨0,0,0⟩
  let arm := fun cond =>
    edit (stmt (.If (.Const (.Bool cond)) [stmt (.Spawn 0 7 [])] []) :: code)
  let args := [number 1 .U8]
  let .rejected .invalid _ _ := Calls.enter (arm true) 8 args b 64 | fail "reached spawn"
  let .rejected .invalid _ _ := Calls.enter p 8 [bit true] b 64 | fail "wrong argument"
  let wrong := edit [stmt (.Return (some (.Const (.Int "17" .U8))))]
  let .rejected .invalid _ _ := Calls.enter wrong 8 args b 64 | fail "wrong result"
  -- The scheduler must reject the same ill-typed return as the data engine.
  let some g := wrong.fns[8]? | fail "wrong function"
  let some m := Calls.prepare wrong g args | fail "wrong store"
  let s := Network.initial Raw.machine wrong 8 0
  unless (Typed.play Raw.machine Calls.engine wrong g b codes unit 64 s (Calls.boot g 8 m b)).isNone do
    fail "scheduler accepted an ill-typed return"
  unless (Typed.execute wrong 8 args b 64 Calls.noInput codes 0).isNone &&
      (Typed.execute p 8 [bit true] b 64 Calls.noInput codes 0).isNone &&
      (Typed.execute (arm true) 8 args b 64 Calls.noInput codes 0).isNone do
    fail "scheduler accepted a rejected call"
  exercise (arm false) (fixed 8 args (bit true))

def main (args : List String) : IO Unit := do
  let root::_ := args | fail "provide Windows Core directory"
  let mut count := 0
  let mut steps := 0
  let mut edit := 0
  for (name,samples) in entryCases do
    let p ← source root name
    unless p.package == name do fail s!"wrong Core {name}"
    if name == "gate" || name == "files" then
      let some i := p.entry | fail "entry"
      let .rejected .invalid _ _ := Calls.enter p i [] b 4096 | fail s!"{name} host entry"
      unless (Typed.execute p i [] b 4096 Calls.noInput codes 0).isNone do
        fail s!"{name} accepted a host call"
    else
      unless samples.any (fun t => some t.index == p.entry) do fail s!"missing main {name}"
    if name == "gate" then edit ← gateEdits p
    for t in samples do
      steps := steps + (← exercise p t)
      count := count + 1
  IO.println s!"{count} typed calls in {entryCases.length} Windows programs plus one edited branch."
  IO.println s!"{4*(count+1)} scheduler replays and forged returns, {4*(steps+edit)} checked prefixes."
