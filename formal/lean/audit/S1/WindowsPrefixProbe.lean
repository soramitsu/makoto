import WindowsPrefixConstruction

/-! A nullary task reads the next byte after a join or a declined
    spawn. EOF gives zero but still consumes one oracle position. -/
open Makoto.S1 Schema Cooperative Network Raw.Full Typed
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def q : Fork.Invocation.Request :=
  ⟨64,⟨256,8⟩,[],Calls.noInput,⟨0,0,0,16,16⟩,⟨unit,bit true,bit false⟩,128,16⟩
private def span := Span.mk 0 0 0
private def word : Schema.Ty := .Int .U8
private def zero : Schema.Operand := .Const (.Int "0" .U8)
private def make (label : String) (types : List Schema.Ty) (ret : Schema.Ty)
    (effects : List Schema.Effect) (body : Option Raw.Block) : Func :=
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  ⟨⟨"main",label⟩,false,false,false,false,[],[],ret,locals,[],[],none,[],effects,body,none,false,span⟩

private def read (dst site : Nat) : Stmt := ⟨.Call (some dst) (.Fn 1) [] [],site,span⟩
private def ret (x : Schema.Operand) (site : Nat) : Stmt := ⟨.Return (some x),site,span⟩
private def sample (site slot : Nat) (twice : Bool := false) : Raw.Block :=
  let eof := if twice then [read (slot+2) (site+3),ret zero (site+4)] else [ret zero (site+3)]
  let hit := [ret (.Copy (slot+1)) (site+2)]
  [read slot site,⟨.Switch (.Copy slot) [⟨.Some (some (slot+1)),hit⟩,⟨.None,eof⟩],site+1,span⟩]

private inductive Reads where
  | caller | worker | afterEOF | both
  deriving BEq

private def fixture (mode : Reads) (allowLast : Bool := true) : IO (List UInt8) := do
  let reader := {make "read_byte" [] Calls.byteType [.Io] none with
    name := ⟨"@builtin","read_byte"⟩,isPublic := true,intrinsic := some .ReadByte,
    span := ⟨4294967295,0,0⟩}
  let worker := if mode == .worker || mode == .both then
    make "worker" [Calls.byteType,word] word [.Io] (some (sample 0 0))
    else make "worker" [] word [] (some [ret zero 0])
  let task := Schema.Ty.Task word
  let joinFn := {make "join" [task] word [.Thread] none with
    name := ⟨"@builtin","task_join"⟩,params := [⟨0,.Value⟩],intrinsic := some (.Sync .TaskJoin)}
  let pause := {make "yield" [] .Unit [.Thread] none with
    name := ⟨"@builtin","task_yield"⟩,intrinsic := some (.Sync .TaskYield)}
  let good : Raw.Block := [⟨.Call none (.Fn 3) [] [],2,span⟩,
    ⟨.Call (some 2) (.Fn 2) [.Value (.Move 1)] [],3,span⟩] ++
    (if mode == .worker then [ret (.Copy 2) 4] else sample 4 3)
  let body : Raw.Block := [⟨.Spawn 0 0 [],0,span⟩,
    ⟨.Switch (.Move 0) [⟨.Bind 1 [some 1],good⟩,⟨.None,sample 10 3 (mode == .afterEOF)⟩],1,span⟩]
  let op := if allowLast then SpecBinOp.Le else .Lt
  let post : Spec := ⟨.Binary op ⟨.Result,word,span⟩ ⟨.Int "255",word,span⟩,.Bool,span⟩
  let parent := {make "read" [.Option task,task,word,Calls.byteType,word,Calls.byteType]
    word [.Thread,.Alloc,.Io] (some body) with ensures := [⟨post,.Inline,span⟩]}
  let p : Program := ⟨"prefix",["src/main.mkt"],[],[],[],[],
    [worker,reader,joinFn,pause,parent],[],some 4⟩
  let some (size,bits) := Windows.CoreBytes.encode 256 (Schema.encode p) | fail "encoding"
  return (List.range size).map fun i => (bits >>> (8*i)).toUInt8

private def stream (x : Option UInt8) : Calls.Oracle := fun i =>
  if i == 0 then x else some (i+40).toUInt8

private def cases1 : List (Option UInt8) := none :: (List.range 256).map (some ∘ Nat.toUInt8)

private def trace (k : Fork.Domain.Plan) (mode : Reads) (x : Option UInt8)
    (pass : Bool := true) : IO Fork.Domain.Evidence := do
  let req := {q with input := stream x}
  let some a := Fork.Domain.row k req [] | fail "read replay"
  let got := number (x.getD 0).toNat .U8
  let issued := if mode == .both then number 41 .U8 else got
  let child := mode == .worker || mode == .both
  let extra := mode == .afterEOF && x.isNone
  let some n := Fork.Prefix.count k.core k.entry q.budget [] req.input a.yes a.no | fail "count"
  unless a.yes.parent.value == issued && a.no.out.value == got &&
      a.yes.worker.value == (if child then got else number 0 .U8) &&
      a.yes.worker.memory.input 0 == (if child then some 41 else x) &&
      a.yes.parent.memory.input 0 == (if mode == .both then some 42 else some 41) &&
      a.no.out.memory.input 0 == (if extra then some 42 else some 41) &&
      n == (if mode == .both || extra then 2 else 1) &&
      Fork.Invocation.accepts req a == pass do fail "wrong byte, residual input or count"
  return ⟨[],a.grant,a.refusal⟩

private def exercise (mode : Reads) (valid : Bool) : IO Unit := do
  let bs ← fixture mode valid
  let some k := Fork.Domain.prepare bs q.depth 1 | fail "prepare reader"
  unless k.inputs == [[]] && !Fork.Stdin.quiet k.core do fail "nullary reader"
  let some es := Fork.Prefix.record k q 1 257 | fail "record all prefixes"
  unless es.length == cases1.length do fail "missing prefixes"
  for e in es, x in cases1 do
    let expected ← trace k mode x (valid || x != some 255)
    unless e.bytes == [x] && e.rows == [expected] do fail "prefix key or evidence"
    if x.isNone || x == some 255 then
      let rerun := Fork.Domain.replay bs {q with input := stream x} 1 e.rows
      unless rerun.isSome == (valid || x != some 255) do fail "suffix replay"
  let replay := Fork.Prefix.verify bs q 1 1 257
  unless (replay es).isSome == valid do fail "contract validity"
  if !valid then return
  let alt := {q with input := stream (some 201)}
  unless (Fork.Prefix.verify bs alt 1 1 257 es).isSome do fail "base request affected enumeration"
  if mode == .worker then return
  let a::b::tail := es | fail "missing EOF or byte zero"
  for altered in [es.dropLast,b::a::tail,{a with bytes := b.bytes}::b::tail,
      {a with rows := b.rows}::b::tail,{a with rows := []}::b::tail] do
    if (replay altered).isSome then fail "modified input evidence"
  if Fork.Prefix.limitFor q != 32 || Fork.Prefix.room (Fork.Prefix.limitFor q) 257 ||
      (Fork.Prefix.record k q 1 256).isSome || (Fork.Prefix.verify bs q 1 1 256 es).isSome ||
      (Fork.Prefix.record k q 0 1).isSome || (Fork.Prefix.record k q 1024 257).isSome then
    fail "prefix budget"

private def overread (mode : Reads) : IO Unit := do
  let bs ← fixture mode
  let some k := Fork.Domain.prepare bs q.depth 1 | fail "prepare overread"
  for x in [none,some 255] do
    let _ ← trace k mode x
  unless (Fork.Prefix.sample k q 2 true []).isSome &&
      (Fork.Prefix.sample k {q with input := stream (some 255)} 1 true []).isSome ==
        (mode == .afterEOF) do fail "wrong overread path"
  if (Fork.Prefix.record k q 1 257).isSome then fail "ignored second read"

/-- A successful spawn gives the first observation to the worker.
    The parent sees the second. A declined spawn leaves the first
    observation for the parent. Compare every pair of return lists
    with the corresponding single-byte caller returns. -/
private def pairs : IO Unit := do
  let bs ← fixture .both
  let some k := Fork.Domain.prepare bs q.depth 1 | fail "prepare pair"
  let total := 257*257
  if (Fork.Prefix.record k q 2 (total-1)).isSome then fail "partial pair table"
  let some es := Fork.Prefix.record k q 2 total | fail "record pair"
  let single ← fixture .caller
  let some unitPlan := Fork.Domain.prepare single q.depth 1 | fail "prepare singles"
  let mut singles := #[]
  for x in cases1 do
    let out ← trace unitPlan .caller x
    singles := singles.push out
  unless es.length == total do fail "wrong table length"
  for e in es, i in [:total] do
    let row := i / 257
    let col := i % 257
    let some a := singles[row]? | fail "row index"
    let some b := singles[col]? | fail "column index"
    unless e.bytes == [cases1[row]!,cases1[col]!] &&
        e.rows == [{a with grant := b.grant}] do fail s!"wrong return at pair {i}"
  unless (Fork.Prefix.verify bs q 1 2 total es).isSome do fail "pair replay"
  IO.println "Replayed 66,049 input pairs. Both return lists matched the independent one-byte calls."

def main (args : List String) : IO Unit := do
  if args == ["--pairs"] then return ← pairs
  -- The scheduler passes the package paths to every probe.
  unless args.all (·.endsWith ".json") do fail "expected package paths or --pairs"
  exercise .caller true
  exercise .worker true
  exercise .caller false
  overread .afterEOF
  overread .both
  IO.println "Checked EOF and 256 bytes read by the caller or worker, including unread suffixes."
  IO.println "Rejected five transcript edits, short caps, two overreads and a claim false only at byte 255."
