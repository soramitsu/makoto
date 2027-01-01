import WindowsWorkerConcurrent

/-! The child runs the actual Codec round_trip. Its parent adds a word,
    updates an exclusive parameter and returns it. Check the old argument,
    updated argument, result and wrapping arithmetic on the decoded entry. -/
open Makoto.S1 Schema Cooperative Network Raw.Full Typed
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def budget : Raw.Budget := ⟨256,8⟩
private def sizes : Fork.Sizes := ⟨0,0,0,128,4⟩
private def span := Span.mk 0 0 0
private def word : Schema.Ty := .Int .U16
private def lit (n : Nat) : Spec := ⟨.Int (toString n),word,span⟩
private def math (k : SpecKind) : Spec := ⟨k,.MathInt,span⟩
private def prop (k : SpecKind) : Spec := ⟨k,.Bool,span⟩
private def rel (op : SpecBinOp) (x y : Spec) := prop (.Binary op x y)
private def clause (s : Spec) : Clause := ⟨s,.Inline,span⟩
private def arg : Spec := ⟨.Local 0,word,span⟩
private def oldArg : Spec := ⟨.Old arg,word,span⟩
private def result : Spec := ⟨.Result,word,span⟩

private def claims : List Clause :=
  let plus := math (.Binary .Add (math (.Lift oldArg)) (math (.Int "17")))
  let reduced := math (.Binary .Mod plus (math (.Int "65536")))
  let wrapped : Spec := ⟨.Machine .AddWrap .U16 [oldArg,lit 17],word,span⟩
  [clause (rel .Eq result arg),clause (rel .Ne arg oldArg),
   clause (rel .Eq arg wrapped),clause (rel .Eq (math (.Lift result)) reduced),
   clause (rel .Iff (rel .Gt oldArg (lit 65518)) (rel .Lt result oldArg))]

private def both : List Clause :=
  let wrapped : Spec := ⟨.Machine .AddWrap .U16 [oldArg,lit 17],word,span⟩
  [clause (rel .Eq result arg),
   clause (rel .Or (rel .Eq arg oldArg) (rel .Eq arg wrapped))]

private def unsupported :=
  prop (.Forall [⟨0,"i",.Bool,none⟩] (prop (.Bool true)))

private def make (label : String) (types : List Schema.Ty) (mode : ParamMode)
    (effects : List Schema.Effect) (body : Option Raw.Block) : Func :=
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  ⟨⟨"main",label⟩,false,false,false,false,[],[⟨0,mode⟩],word,locals,
    [],[],none,[],effects,body,none,false,span⟩

private def bytes (p : Program) (post : List Clause) (missing := false) : IO (List UInt8) := do
  let task := Schema.Ty.Task word
  let joinFn := {make "join" [task] .Value [.Thread] none with
    name := ⟨"@builtin","task_join"⟩,intrinsic := some (.Sync .TaskJoin)}
  let good : Raw.Block := [
    ⟨.Call (some 3) (.Fn p.fns.length) [.Value (.Move 2)] [],2,span⟩,
    ⟨.Let 4 (.Binary .AddWrap (.Copy 3) (.Const (.Int "17" .U16))),3,span⟩,
    ⟨.Assign ⟨0,[]⟩ (.Copy 4),4,span⟩,⟨.Return (some (.Copy 0)),5,span⟩]
  let bad : Raw.Block := [⟨.Return (some (.Copy 0)),6,span⟩]
  let bad : Raw.Block := if missing then
    ⟨.Spawn 1 (p.fns.length+2) [.Copy 0],7,span⟩ :: bad else bad
  let body : Raw.Block := [⟨.Spawn 1 10 [.Copy 0],0,span⟩,
    ⟨.Switch (.Move 1) [⟨.Bind 1 [some 2],good⟩,⟨.None,bad⟩],1,span⟩]
  let parent := {make "add" [word,.Option task,task,word,word] .RefMut
    [.Thread,.Alloc] (some body) with ensures := post}
  let q := {p with fns := p.fns ++ [joinFn,parent],entry := some (p.fns.length+1)}
  let some (size,bits) := Windows.CoreBytes.encode 256 (Schema.encode q) | fail "encoding"
  return (List.range size).map fun i => (bits >>> (8*i)).toUInt8

private def exercise (bs : List UInt8) (n : Nat) : IO Unit := do
  let args := [number n .U16]
  let some (p,fid,r) := Fork.verifyPost bs budget args Calls.noInput sizes |
    fail s!"true postconditions for {n}"
  let some (_program,rootId,joinedResult) := Fork.verifyWindows bs 64 budget args Calls.noInput sizes |
    fail s!"Windows worker replay for {n}"
  unless rootId == fid && joinedResult.worker.value == r.worker.value &&
      joinedResult.parent.value == r.parent.value do fail "changed Windows replay"
  let some f := p.fns[fid]? | fail "caller"
  let v := r.parent.value
  let t := r.parent.memory.live.store
  unless f.ensures.length == claims.length && r.worker.value == number n .U16 &&
      v == number ((n+17)%65536) .U16 && t.locals[0]? == some v do fail "joined result"
  let deep := (List.range 66).foldl (fun x _ => prop (.Not x)) (prop (.Bool true))
  let div := math (.Binary .Div (math (.Int "1")) (math (.Int "0")))
  let unknown := prop (.Call p.specFns.length [])
  let edits := [deep,rel .Eq div div,prop (.If (prop (.Bool true)) (prop (.Bool true)) unknown),
    rel .Eq ⟨.Local 4,word,span⟩ result,rel .Eq ⟨.Int "bad",word,span⟩ (lit 0)]
  for edit in edits do
    if Fork.Post.clauses p {f with ensures := [clause edit]} args t v then fail "unsupported term"
  if Fork.Post.clauses p f [number (n+1) .U16] t v ||
      Fork.Post.clauses p f args {t with locals := t.locals.set 0 (number n .U16)} v ||
      Fork.Post.clauses p f args t (number n .U16) then fail "wrong state"

private def interleaved (shared : List UInt8) (n : Int) (v : Raw.Full.Value) : IO Unit := do
  let args := [number n .U16]
  let past : Fork.Changes := [.fail,.skip]
  let check := Fork.verifyInterleaved shared 64 budget args Calls.noInput sizes sizes.afterFuel
  let bad := number ((n + 1) % 65536) .U16
  let trace (early : Bool) (returned copied : Raw.Full.Value) (who : Nat) : Fork.Changes :=
    let done := Lifecycle.Windows.Change.update 3 (.finish returned) .keep
    let wait := Lifecycle.Windows.Change.update 3 (.reserve 1) .keep
    [.spawn 1,if early then done else wait,.update 4 (.detach 1) .keep,
     if early then wait else done,.skip,.update 3 (.collect 1) (.copy who copied),
     .update 4 (.finish bad) (.drop bad)]
  for early in [false,true] do
    let some (_,_,result,_,⟨2,[]⟩,⟨5,[]⟩) := check past (trace early v v 1) |
      fail "join interleaving"
    unless result.worker.value == v do fail "different worker"
    if (check past (trace early bad bad 1)).isSome then fail "substituted publication and copy"
    if (check past (trace early v bad 1)).isSome then fail "changed copy"
    if (check past (trace early v v 4)).isSome then fail "different recipient"
    if (check [.spawn 1] (trace early v v 1)).isSome then fail "different starting pool"

def main (args : List String) : IO Unit := do
  let file ← match args with
    | [root] => pure (if root.endsWith "codec.json" then System.FilePath.mk root
                      else System.FilePath.mk root / "codec.json")
    | paths => do
      let [codec] := paths.filter (·.endsWith "codec.json") | fail "provide one Codec input"
      pure (System.FilePath.mk codec)
  let some p := Raw.decode (← IO.FS.readBinFile file).data.toList | fail "Codec"
  let some helper := p.fns[10]? | fail "round trip"
  unless p.package == "codec" && helper.name.name == "round_trip" do fail "wrong input"
  let original ← bytes p claims
  for n in [0,17,65518,65519,65535] do exercise original n
  let shared ← bytes p both
  for n in [0,17,65518,65519,65535] do
    let args := [number n .U16]
    let some (_program,_fid,pair,denial) :=
      Fork.verifyOutcomes shared 64 budget args Calls.noInput sizes sizes.afterFuel |
      fail "both launch outcomes"
    unless pair.worker.value == number n .U16 && pair.parent.value == number ((n+17)%65536) .U16 &&
        denial.out.value == number n .U16 && denial.out.memory.live.store.locals[0]? == some denial.out.value do
      fail "changed recovery or success result"
    interleaved shared n pair.worker.value
    if (Fork.verifyOutcomes original 64 budget args Calls.noInput sizes sizes.afterFuel).isSome then
      fail "success-only contract on refusal"
  let missing ← bytes p claims true
  let input := [number 65535 .U16]
  if (Fork.verifyOutcomes shared 64 budget input Calls.noInput sizes 0).isSome then
    fail "missing refusal fuel"
  if (Fork.verifyOutcomes shared 64 budget input Calls.noInput {sizes with workerFuel := 0}
      sizes.afterFuel).isSome then fail "missing worker fuel"
  unless (Fork.verifyPost missing budget input Calls.noInput sizes).isSome do fail "unreached arm"
  if (Fork.verifyWindows missing 64 budget input Calls.noInput sizes).isSome then
    fail "absent target in unreached arm"
  if (Fork.verifyWindows original 0 budget input Calls.noInput sizes).isSome then fail "zero depth"
  for post in [claims ++ [clause (rel .Eq result oldArg)],claims ++ [clause unsupported],[]] do
    let altered ← bytes p post
    unless (Fork.verify altered budget input Calls.noInput sizes).isSome do fail "changed execution"
    if (Fork.verifyPost altered budget input Calls.noInput sizes).isSome then fail "postcondition accepted"
    if (Fork.verifyWindows altered 64 budget input Calls.noInput sizes).isSome then
      fail "Windows postcondition accepted"
  IO.println "Ten interleaved joins returned the checked Codec value. Rejected 40 changed histories."
  IO.println "Both launch outcomes met two shared postconditions at five inputs. Rejected five success-only claims and two fuel cuts."
  IO.println "Windows checked five joined invocations and refused zero scan depth and a missing spawn target."
  IO.println "Five caller postconditions at five inputs, including both sides of U16 wrap."
  IO.println "Rejected false, unsupported and empty contracts with successful ordinary runs."
  IO.println "Rejected wrong inputs, mutable stores, results and unsupported expressions."
