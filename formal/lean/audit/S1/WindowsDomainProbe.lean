import WindowsDomainCertificate

/-! The changed contract has exactly one counterexample. It comes
    after 255 passing invocations. A cap cannot truncate the domain. -/
open Makoto.S1 Schema Cooperative Network Raw.Full Typed
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def budget : Raw.Budget := ⟨256,8⟩
private def codes : Codes Raw.Full.Value := ⟨unit,bit true,bit false⟩
private def sizes : Fork.Sizes := ⟨0,0,0,128,4⟩
private def span := Span.mk 0 0 0
private def word : Schema.Ty := .Int .U8
private def lit (n : Nat) : Spec := ⟨.Int (toString n),word,span⟩
private def prop (k : SpecKind) : Spec := ⟨k,.Bool,span⟩
private def rel (op : SpecBinOp) (x y : Spec) := prop (.Binary op x y)
private def clause (s : Spec) : Clause := ⟨s,.Inline,span⟩
private def arg : Spec := ⟨.Local 0,word,span⟩
private def oldArg : Spec := ⟨.Old arg,word,span⟩
private def result : Spec := ⟨.Result,word,span⟩

private def claims : List Clause :=
  let wrapped : Spec := ⟨.Machine .AddWrap .U8 [oldArg,lit 17],word,span⟩
  [clause (rel .Eq result arg),clause (rel .Eq arg wrapped)]

private def make (label : String) (types : List Schema.Ty) (mode : ParamMode)
    (effects : List Schema.Effect) (body : Option Raw.Block) : Func :=
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  ⟨⟨"main",label⟩,false,false,false,false,[],[⟨0,mode⟩],word,locals,
    [],[],none,[],effects,body,none,false,span⟩

private def bytes (p : Program) (post : List Clause) (pre : List Clause := []) :
    IO (List UInt8) := do
  let task := Schema.Ty.Task word
  let joinFn := {make "join" [task] .Value [.Thread] none with
    name := ⟨"@builtin","task_join"⟩,intrinsic := some (.Sync .TaskJoin)}
  let pause := {joinFn with
    name := ⟨"@builtin","task_yield"⟩,intrinsic := some (.Sync .TaskYield),locals := [],params := [],ret := .Unit}
  let good : Raw.Block := [
    ⟨.Call none (.Fn (p.fns.length+1)) [] [],2,span⟩,
    ⟨.Call (some 3) (.Fn p.fns.length) [.Value (.Move 2)] [],3,span⟩,
    ⟨.Let 4 (.Binary .AddWrap (.Copy 3) (.Const (.Int "17" .U8))),4,span⟩,
    ⟨.Assign ⟨0,[]⟩ (.Copy 4),5,span⟩,⟨.Return (some (.Copy 0)),6,span⟩]
  let bad : Raw.Block := [
    ⟨.Let 4 (.Binary .AddWrap (.Copy 0) (.Const (.Int "17" .U8))),7,span⟩,
    ⟨.Assign ⟨0,[]⟩ (.Copy 4),8,span⟩,⟨.Return (some (.Copy 0)),9,span⟩]
  let body : Raw.Block := [⟨.Spawn 1 0 [.Copy 0],0,span⟩,
    ⟨.Switch (.Move 1) [⟨.Bind 1 [some 2],good⟩,⟨.None,bad⟩],1,span⟩]
  let parent := {make "add" [word,.Option task,task,word,word] .RefMut
    [.Thread,.Alloc] (some body) with requires := pre,ensures := post}
  let q := {p with fns := p.fns ++ [joinFn,pause,parent],entry := some (p.fns.length+2)}
  let some (size,bits) := Windows.CoreBytes.encode 256 (Schema.encode q) | fail "encoding"
  return (List.range size).map fun i => (bits >>> (8*i)).toUInt8

private def base : Program :=
  let worker := make "identity" [word] .Value [] (some [⟨.Return (some (.Copy 0)),0,span⟩])
  ⟨"domain",["src/main.mkt"],[],[],[],[],[worker],[],some 0⟩

private def q : Fork.Invocation.Request := ⟨64,budget,[],Calls.noInput,sizes,codes,128,4⟩
open Fork.Domain in
private def transcript (bs : List UInt8) (k : Fork.Domain.Plan) : IO Unit := do
  let some es := record k q | fail "record"
  let a::b::rest := es | fail "two inputs"
  let first::tail := a.grant | fail "first obligation"
  unless es.length == 256 && es.all (fun e => e.grant.length == 2 && e.refusal.length == 2) &&
      es.map Evidence.args == k.inputs && Fork.Stdin.quiet k.core do fail "transcript shape"
  let stream : Calls.Oracle := fun j => some (j+23).toUInt8
  for req in [q,{q with input := stream}] do
    unless (verify bs req 256 es).isSome do fail "same obligations on a different stream"
  let reader := {make "read_byte" [] .Value [.Io] none with
    name := ⟨"@builtin","read_byte"⟩,
    isPublic := true,params := [],ret := .Option word,intrinsic := some .ReadByte,
    span := ⟨4294967295,0,0⟩}
  if Fork.Stdin.quiet {k.core with fns := k.core.fns ++ [reader]} then fail "reader"
  let swapped := {a with grant := a.refusal,refusal := a.grant}
  let moved := {a with grant := {first with site := some 9} :: tail}
  for changed in [es.dropLast,a::es,b::a::rest,{a with args := b.args}::b::rest,
      swapped::b::rest,moved::b::rest,{a with grant := tail}::b::rest,
      {a with refusal := a.refusal.reverse}::b::rest] do
    if (replay bs q 256 changed).isSome then fail "altered transcript"

private def axes : IO Unit := do
  let unary := make "signed" [.Int .I8] .Value [] none
  let mixed := {make "mixed" [.Bool,.Int .I8,.Unit] .Value [] none with
    params := [⟨0,.Value⟩,⟨1,.RefMut⟩,⟨2,.Value⟩]}
  let enum := Fork.Domain.enumerate
  let some rows := enum mixed 512 | fail "mixed domain"
  let signed := (List.range 256).map fun (i : Nat) => number (if i < 128 then i else (i : Int)-256) .I8
  let expected := [false,true].flatMap fun b => signed.map fun n => [bit b,n,unit]
  unless rows == expected && rows.length == 512 do fail "signed product"
  let noArgs := {unary with params := []}
  unless enum noArgs 1 == some [[]] && (enum noArgs 0).isNone do fail "nullary"
  for f in [make "wide" [.Int .U64] .Value [] none,make "slice" [.Slice word] .Value [] none,
      {unary with requires := [clause (prop (.Bool true))]},{unary with locals := []}] do
    if (enum f 512).isSome then fail "invalid domain"
  if (enum mixed 511).isSome then fail "partial product"

private def changed := claims ++ [clause (prop (.Not (rel .Eq result (lit 16))))]

private def lastInput : IO Unit := do
  let bs ← bytes base changed
  let some k := Fork.Domain.prepare bs q.depth 256 | fail "changed contract"
  let first := (List.range 255).map fun (n : Nat) => [number n .U8]
  let last := [number 255 .U8]
  unless k.inputs == first ++ [last] && first.all (Fork.Domain.checkOne k q) do
    fail "counterexample prefix"
  let some a := Fork.Domain.row k q last | fail "missing counterexample"
  unless a.yes.parent.value == number 16 .U8 && a.no.out.value == number 16 .U8 &&
      a.grant.length == 3 && a.refusal.length == 3 do fail "counterexample return"
  if Fork.Invocation.accepts {q with args := last} a || (Fork.Domain.check bs q 256).isSome then
    fail "accepted invalid contract"
  let some es := Fork.Domain.record k q | fail "record invalid"
  if (Fork.Domain.replay bs q 256 es).isSome then fail "replayed invalid contract"

open Fork.Domain in
private def guarded : IO Unit := do
  let exclude (n : Nat) := clause (rel .Ne arg (lit n))
  let bs ← bytes base changed [exclude 255]
  let some k := check bs q 256 | fail "guarded contract"
  let first := (List.range 255).map fun (n : Nat) => [number n .U8]
  let some es := record k q | fail "guarded transcript"
  unless k.inputs == first && es.map Evidence.args == first &&
      es.all (fun e => e.grant.length == 3 && e.refusal.length == 3) &&
      (verify bs q 256 es).isSome do fail "guarded replay"
  if (prepare bs q.depth 255).isSome then fail "cap applied after filtering"
  let bad ← bytes base changed [exclude 254]
  let some plan := prepare bad q.depth 256 | fail "changed guard"
  unless plan.inputs == first.dropLast ++ [[number 255 .U8]] do fail "changed selection"
  let some invalid := record plan q | fail "record changed guard"
  if (check bad q 256).isSome || (replay bad q 256 invalid).isSome then
    fail "guard admits counterexample"
  let small := clause (rel .Lt arg (lit 3))
  let before ← bytes base changed [small,exclude 1]
  let after ← bytes base changed [small,exclude 0]
  let some left := check before q 256 | fail "first pair"
  let some right := check after q 256 | fail "second pair"
  let some old := record left q | fail "record pair"
  unless left.inputs == [[number 0 .U8],[number 2 .U8]] &&
      right.inputs == [[number 1 .U8],[number 2 .U8]] &&
      (replay before q 256 old).isSome && (replay after q 256 old).isNone do fail "stale pair"
  -- Only the excluded last tuple divides by zero in the second clause.
  let diff : Spec := ⟨.Binary .Sub (lit 255) arg,word,span⟩
  let div : Spec := ⟨.Binary .Div diff diff,word,span⟩
  let hidden := [exclude 255,clause (rel .Eq div (lit 1))]
  unless first.all (fun xs => predicate k.core k.fn xs hidden == some true) &&
      (predicate k.core k.fn [number 255 .U8] hidden).isNone do fail "masked division"
  for pre in [[clause (prop (.Bool false))],[clause (prop (.Bound 0))],[clause (lit 1)],hidden] do
    let test ← bytes base changed pre
    let some (_,j,_) := Fork.Invocation.verifyTable test | fail "guard fixture table"
    unless (Registry.check test q.depth j).isSome do fail "guard fixture registry"
    if (prepare test q.depth 256).isSome then fail "empty or unsupported guard"

def main : IO Unit := do
  axes
  let bs ← bytes base claims
  let some k := Fork.Domain.check bs q 256 | fail "byte entry"
  unless k.entry == 3 && k.inputs == (List.range 256).map (fun (n : Nat) => [number n .U8]) do
    fail "unsigned domain"
  if (Fork.Domain.check bs q 255).isSome then fail "short input cap"
  for req in [{q with budget := ⟨1,8⟩},{q with fuel := 1},{q with deniedFuel := 0}] do
    if (Fork.Domain.check bs req 256).isSome then fail "short budget"
  lastInput
  transcript bs k
  guarded
  IO.println "Checked 256 U8 calls and 512 Bool, I8 and Unit tuples in order."
  IO.println "Rejected short budgets, partial domains and a contract false only at input 255."
  IO.println "Replayed 1,024 obligations on two streams. Rejected eight edits and a false transcript."
  IO.println "Verified 255 guarded inputs. Rejected a changed guard, stale rows and four invalid selections."
