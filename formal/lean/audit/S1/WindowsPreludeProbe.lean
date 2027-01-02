import WindowsPreludeVerify

/-! Read an optional byte and update a mutable argument before spawn.
    Both paths keep the entry value for old and resume after the read. -/
open Makoto.S1 Schema Cooperative Network Raw.Full Typed
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def q : Fork.Invocation.Request :=
  ⟨64,⟨256,8⟩,[number 250 .U8],fun i => [37,41,43,47][i]?,
    ⟨5,0,0,8,8⟩,⟨unit,bit true,bit false⟩,128,8⟩
private def span := Span.mk 0 0 0
private def word : Schema.Ty := .Int .U8
private def read (slot site : Nat) : Stmt := ⟨.Call (some slot) (.Fn 1) [] [],site,span⟩
private def ret (slot site : Nat) : Stmt := ⟨.Return (some (.Copy slot)),site,span⟩

private def make (label : String) (types : List Schema.Ty) (mode : ParamMode)
    (effects : List Schema.Effect) (body : Option Raw.Block) : Func :=
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  ⟨⟨"main",label⟩,false,false,false,false,[],[⟨0,mode⟩],word,locals,
    [],[],none,[],effects,body,none,false,span⟩

private def claims (delta : Nat) : List Clause :=
  let arg : Spec := ⟨.Local 0,word,span⟩
  let amount : Spec := ⟨.Int (toString delta),word,span⟩
  let next : Spec := ⟨.Machine .AddWrap .U8 [⟨.Old arg,word,span⟩,amount],word,span⟩
  let eq (x y : Spec) : Clause := ⟨⟨.Binary .Eq x y,.Bool,span⟩,.Inline,span⟩
  [eq ⟨.Result,word,span⟩ arg,eq arg next]

private def fixture (k : Nat) (delta : Nat := 37) (bad : Bool := false)
    (longEOF : Bool := false) : IO (List UInt8) := do
  let worker := make "worker" [word,Calls.byteType] .Value [.Io] (some [read 1 0,ret 0 1])
  let reader := {make "read_byte" [] .Value [.Io] none with
    name := ⟨"@builtin","read_byte"⟩,isPublic := true,params := [],ret := Calls.byteType,
    intrinsic := some .ReadByte,span := ⟨4294967295,0,0⟩}
  let task := Schema.Ty.Task word
  let joinFn := {make "join" [task] .Value [.Thread] none with
    name := ⟨"@builtin","task_join"⟩,intrinsic := some (.Sync .TaskJoin)}
  let pause := {make "yield" [] .Value [.Thread] none with
    name := ⟨"@builtin","task_yield"⟩,params := [],ret := .Unit,intrinsic := some (.Sync .TaskYield)}
  let add (x : Schema.Operand) (site : Nat) : Raw.Block :=
    [⟨.Let 3 (.Binary .AddWrap (.Copy 0) x),site,span⟩,
     ⟨.Assign ⟨0,[]⟩ (.Copy 3),site+1,span⟩]
  let yields : Raw.Block := (List.range k).map fun i => ⟨.Call none (.Fn 3) [] [],8+i,span⟩
  let grant := yields ++ [⟨.Call (some 6) (.Fn 2) [.Value (.Move 5)] [],k+8,span⟩,
    read 7 (k+9),ret 6 (k+10)]
  let fallback := Schema.Operand.Const (.Int "37" .U8)
  let eof : Raw.Block := if longEOF then
    ⟨.Let 2 (.Use fallback),k+13,span⟩ :: add (.Copy 2) 4 else add fallback 4
  let body : Raw.Block := [read 1 0,
    ⟨.Switch (.Copy 1) [⟨.Some (some 2),add (.Copy (if bad then 7 else 2)) 2⟩,
      ⟨.None,eof⟩],1,span⟩,
    ⟨.Spawn 4 0 [.Copy 0],6,span⟩,⟨.Switch (.Move 4)
      [⟨.Bind 1 [some 5],grant⟩,⟨.None,[read 7 (k+11),ret 0 (k+12)]⟩],7,span⟩]
  let parent := {make "add" [word,Calls.byteType,word,word,.Option task,task,word,Calls.byteType]
    .RefMut [.Thread,.Alloc,.Io] (some body) with ensures := claims delta}
  let p : Program := ⟨"prelude",["src/main.mkt"],[],[],[],[],
    [worker,reader,joinFn,pause,parent],[],some 4⟩
  let some (size,bits) := Windows.CoreBytes.encode 256 (Schema.encode p) | fail "encoding"
  return (List.range size).map fun i => (bits >>> (8*i)).toUInt8

private def trace (k : Nat) (early : Fork.Tape) (r : Fork.JoinResults)
    (no : Fork.Invocation.Denial) (n : Nat) : IO Unit := do
  let v := number n .U8
  -- Leaving the switch arm takes a control step without charging a tick.
  unless early.length == 5 && no.start.ticks == 4 && no.capture.args == [v] &&
      no.before.live.store.locals[0]? == some v && no.before.input 0 == some 41 &&
      r.worker.value == v && r.worker.memory.input 0 == some 43 &&
      r.parent.value == v && r.parent.memory.input 0 == some 47 &&
      no.out.value == v && no.out.memory.input 0 == some 43 &&
      r.parent.memory.live.store.locals[0]? == some v &&
      no.out.memory.live.store.locals[0]? == some v &&
      r.parent.state.ticks == k+11 && no.out.state.ticks == 8 do fail "prefix state or cursor"

private def checkRun (k : Nat) (req : Fork.Invocation.Request) (n : Nat)
    (delta : Nat := 37) (valid : Bool := true) : IO Unit := do
  let bs ← fixture k delta
  let some (early,a) := Fork.Prelude.translate k bs req | fail "translate"
  trace k early a.yes a.no n
  for z in a.leaves do
    let .returned v := z.state.pool.stop | fail "unfinished schedule"
    unless v == number n .U8 && z.state.pool.spent + 1 == z.order.length do fail "wrong exit"
  let grant := a.leaves.filter fun z => z.bits == [true]
  let refuse := a.leaves.filter fun z => z.bits == [false]
  unless a.grant.map (·.site) == List.replicate 2 (some (k+10)) &&
      a.refusal.map (·.site) == List.replicate 2 (some (k+12)) &&
      grant.length == k+1 && a.leaves.length == k+2 &&
      refuse.map (·.order) == [List.replicate 9 1] do fail "missing path"
  for j in [:k+1] do
    let order := List.replicate (8+j) 1 ++ [2,2] ++ List.replicate (k-j+2) 1
    unless grant.any (fun z => z.order == order && z.state.pool.spent == k+11) do
      fail "worker position"
  let data := Fork.Prelude.script k early a.yes a.no
  for offset in [2,3] do
    let play := fun {C : Type} (cur : Raw.Cursor C) =>
      Draws.play cur a.core req.budget req.codes req.fuel data
        (Network.initial cur a.core a.entry 5) (· == 2) offset
    let some m := play Raw.machine | fail "machine replay"
    let some s := play Raw.source | fail "source replay"
    unless m.bits == [offset == 2] && m.bits == s.bits && m.order == s.order &&
        a.leaves.any (fun z => z.order == m.order && z.bits == m.bits) do fail "shifted spawn draw"
  let replay := Fork.Prelude.verify k bs req
  unless (replay a.grant a.refusal).isSome == valid do fail "postcondition"
  if !valid then return
  if (replay a.refusal a.grant).isSome || (replay a.grant.dropLast a.refusal).isSome then
    fail "damaged proof"
  let changed := {req with args := [number 249 .U8]}
  let some (_,other) := Fork.Prelude.translate k bs changed | fail "changed input"
  let recheck := Fork.Prelude.verify k bs changed
  unless other.yes.parent.value == number 30 .U8 && (recheck other.grant other.refusal).isSome &&
      (recheck a.grant a.refusal).isNone do fail "stale old argument"

private def controls : IO Unit := do
  let bs ← fixture 3
  let tight := {q with budget := ⟨14,8⟩,sizes := ⟨5,0,0,2,2⟩,fuel := 15,deniedFuel := 2}
  checkRun 3 tight 31
  for req in [{tight with sizes := ⟨4,0,0,2,2⟩},{tight with sizes := ⟨6,0,0,2,2⟩},
      {tight with fuel := 14},{tight with budget := ⟨13,8⟩},{tight with budget := ⟨4,8⟩}] do
    if (Fork.Prelude.translate 3 bs req).isSome then fail "incorrect prefix or budget"
  let bad ← fixture 3 37 true
  unless (Fork.Invocation.verifyTable bad).isSome && (Registry.check bad q.depth 4).isSome do
    fail "invalid read fixture"
  if (Fork.Prelude.translate 3 bad q).isSome then fail "used an uninitialized local"

private def splitLength : IO Unit := do
  let bs ← fixture 2 37 false true
  for (first,n) in [(some 37,5),(none,6)] do
    let req := {q with
      input := fun i => [first,some 41,some 43,some 47][i]?.join
      sizes := {q.sizes with prefixSteps := n}}
    let some (xs,a) := Fork.Prelude.translate 2 bs req | fail "branch length"
    let replay := fun r => Fork.Prelude.verify 2 bs r a.grant a.refusal
    unless xs.length == n && a.yes.parent.value == number 31 .U8 &&
        a.no.out.value == number 31 .U8 && (replay req).isSome do fail "branch contract"
    let other := {req with input := fun i => if i < 3 then req.input i else some 83}
    let some (_,later) := replay other | fail "unread suffix"
    unless later.yes.parent.memory.input 0 == some 83 && later.no.out.memory.input 1 == some 83 do
      fail "lost suffix"
    let wrong := {req with sizes := {q.sizes with prefixSteps := 11-n}}
    if (Fork.Prelude.translate 2 bs wrong).isSome then fail "swapped lengths"

def main : IO Unit := do
  checkRun 0 q 31
  checkRun 3 {q with input := fun i => [none,some 41,some 43,some 47][i]?.join} 31
  checkRun 3 q 31 36 false
  checkRun 0 {q with input := fun i => [38,41,43,47][i]?} 32 37 false
  controls
  splitLength
  IO.println "Replayed a five-step byte read, branch and mutable update before zero or three yields."
  IO.println "Checked both input cursors, worker positions and old values. Rejected false and stale claims."
  IO.println "Rejected wrong prefix lengths, short budgets and an uninitialized local."
  IO.println "Matched five and six steps on the same Core. Rejected swapped lengths and preserved unread input."
