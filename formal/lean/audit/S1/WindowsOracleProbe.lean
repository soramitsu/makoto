import WindowsOracleExact

/-! Two consecutive spawns. The caller uses the selected arm after each
    attempt. A grant yields, joins and receives 17. A refusal writes zero.
    The dynamic observations and the wrapped subtraction are supplied by
    the scripts. Only the cooperative control and receipts are tested. -/
open Makoto.S1 Schema Cooperative Network Draws
set_option autoImplicit false
set_option maxRecDepth 8192

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span := Span.mk 0 0 0
private def word := Schema.Ty.Int .U16
private def codes : Codes Nat := ⟨0,1,2⟩
private def budget : Raw.Budget := ⟨12,8⟩

private def attempt (base site : Nat) : Raw.Block :=
  let yes : Raw.Block := [
    ⟨.Call none (.Fn 2) [] [],site+2,span⟩,
    ⟨.Call (some (base+2)) (.Fn 3) [.Value (.Move (base+1))] [],site+3,span⟩]
  let no : Raw.Block := [⟨.Let (base+2) (.Use (.Const (.Int "0" .U16))),site+4,span⟩]
  [⟨.Spawn base 1 [],site,span⟩,
   ⟨.Switch (.Move base) [⟨.Bind 1 [some (base+1)],yes⟩,⟨.None,no⟩],site+1,span⟩]

private def fixture : IO (List UInt8) := do
  let task := Schema.Ty.Task word
  let locals (ts : List Schema.Ty) :=
    ts.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  let body := attempt 0 0 ++ attempt 3 5 ++ [
    ⟨.Let 6 (.Binary .SubWrap (.Copy 2) (.Copy 5)),10,span⟩,
    ⟨.Return (some (.Copy 6)),11,span⟩]
  let entry : Func := ⟨⟨"two","main"⟩,true,false,false,false,[],[],word,
    locals [.Option task,task,word,.Option task,task,word,word],[],[],none,[],
    [.Thread,.Alloc],some body,none,false,span⟩
  let worker := {entry with
    name := ⟨"two","child"⟩,locals := [],effects := [],
    body := some [⟨.Return (some (.Const (.Int "17" .U16))),12,span⟩]}
  let pause := {entry with
    name := ⟨"@builtin","task_yield"⟩,locals := [],effects := [.Thread],ret := .Unit,
    body := none,intrinsic := some (.Sync .TaskYield)}
  let wait := {pause with
    name := ⟨"@builtin","task_join"⟩,locals := locals [task],params := [⟨0,.Value⟩],
    ret := word,intrinsic := some (.Sync .TaskJoin)}
  let p : Program := ⟨"two",["src/main.mkt"],[],[],[],[],[entry,worker,pause,wait],[],some 0⟩
  let some (len,bits) := Windows.CoreBytes.encode 256 (Schema.encode p) | fail "encoding"
  return (List.range len).map fun i => (bits >>> (8*i)).toUInt8

private def answer (arg := 0) (value := 0) (arm := 0) : Network.Answer Nat :=
  ⟨{arm},false,arg,value,0,Nat.add⟩

private def difference (a b : Bool) : Nat :=
  ((if a then 17 else 0) + 65536 - (if b then 17 else 0)) % 65536

private def spawnAt (i : Nat) (k : Bool → Script Nat) : Script Nat :=
  let go := answer 0
  .fork go (.step go (.step go (.step (answer i) (.step go (k true)))))
    (.step (answer 0 0 1) (.step go (.step go (k false))))

private def script (edit : Nat := 0) : Script Nat :=
  spawnAt 2 fun a =>
    spawnAt (if a || edit == 1 then 3 else 2) fun b =>
      if !a && !b && edit == 2 then .done
      else .step (answer 0) (.step (answer 0 (difference a b)) .done)

private def inputs (root : Script Nat) : Inputs Nat := fun i =>
  if i == 1 then root else if i == 2 || i == 3 then .step (answer 0 17) .done else .done

private def segment (id : Nat) (ok : Bool) : List (List Nat) :=
  if ok then [[1,1,1,id,1,1],[1,1,1,1,id,1]] else [[1,1,1,1]]

private def receipt (id : Nat) (ok : Bool) :
    List (Nat × Network.Reply Nat) → Option (List (Nat × Network.Reply Nat))
  | (1,.data 17)::(1,.unit)::(1,.handle (some i))::xs =>
    if ok && id == i then some xs else none
  | (1,.handle none)::xs => if ok then none else some xs
  | _ => none

private def inspectLeaf (leaf : Draws.Leaf Raw.Window Nat) (a b : Bool) : IO Unit := do
  let s := leaf.state
  let i := if a then 3 else 2
  let next := if b then i+1 else i
  let .returned v := s.pool.stop | fail "missing exit"
  unless leaf.bits == [a,b] && v == difference a b && s.pool.next == next &&
      s.pool.spent == 8+2*(next-2) && s.pool.rest.isEmpty do fail "wrong exit"
  let some before := receipt i b s.pool.log | fail "second receipt"
  let some [] := receipt 2 a before | fail "first receipt"
  for id in [1,2,3] do
    unless (s.stack id).isNone do fail "live stack"
    match leaf.rest id with
    | .done => unless id < next do fail "absent worker consumed an answer"
    | .step _ .done => unless next ≤ id do fail "unused answer"
    | _ => fail "script remainder"

private def project (z : Draws.Leaf Raw.Window Nat) :=
  let result := match z.state.pool.stop with
    | .returned v => some v
    | _ => none
  (z.bits,z.order,result,z.state.pool.spent,z.state.pool.next)

/-- Exercise the scheduler's local capacity calculation at a spawn,
    without claiming execution of thousands of workers. -/
private def capacity (p : Schema.Program) : IO Unit := do
  let entry := Network.initial Raw.machine p 0 0 (V := Nat)
  let a := answer 0
  let data := inputs (.fork a (.step a .done) .done)
  for count in [4094,4095] do
    let peers : List (Thread Unit Nat) := (List.range count).map fun i => ⟨{id := i+2},()⟩
    let s := {entry with pool := {entry.pool with rest := peers,next := count+2}}
    for value in [false,true] do
      let some d := Draws.pick Raw.machine p s data value | fail "capacity draw"
      let issued := value && count == 4094
      let out := Network.spawn s.pool d.answer.allocation
      let granted := match d.rest 1 with
        | .step _ .done => true
        | _ => false
      unless d.bit == some value && d.answer.allocation == value && granted == issued &&
          out.next == count + 2 + (if issued then 1 else 0) do fail "capacity decision"

def main (_ : List String) : IO Unit := do
  let bs ← fixture
  let some p := Registry.check bs 64 0 | fail "registry"
  capacity p
  let verify := Draws.verify bs 64 budget codes
  let data := inputs (script 0)
  let some leaves := verify 14 data | fail "incomplete tree"
  unless leaves.length == 9 do fail "branch count"
  let checked := Draws.exactSet bs 64 budget codes 14 data project
  let some (_,0,observed) := checked ((List.range 16).map (BitVec.ofNat 64)) | fail "seed witnesses"
  unless observed == leaves.map project do fail "witness set"
  if (checked [0]).isSome || (checked []).isSome then fail "missing seed"
  for a in [false,true] do
    for b in [false,true] do
      let mut seen := []
      for k in [:16] do
        let alloc := fun (i : Nat) => if i == 7 then a else if i == 8 then b else false
        let x := Network.initial Raw.machine p 0 (BitVec.ofNat 64 k)
        let some leaf := Draws.play Raw.machine p budget codes 14 data x alloc 7 | fail "play"
        inspectLeaf leaf a b
        let moved := fun (i : Nat) => if i == 13 then a else if i == 14 then b else true
        let y := Network.initial Raw.source p 0 (BitVec.ofNat 64 k)
        let some same := Draws.play Raw.source p budget codes 14 data y moved 13 | fail "source"
        let .returned v := same.state.pool.stop | fail "source exit"
        unless (same.bits,same.order,some v,same.state.pool.spent,same.state.pool.next) ==
            project leaf do fail "relocated oracle"
        seen := leaf.order :: seen
      for u in segment 2 a do
        for v in segment (if a then 3 else 2) b do
          let order := u ++ v ++ [1,1]
          unless seen.contains order do fail "missing seeded order"
          let some leaf := leaves.find? (fun z => z.bits == [a,b] && z.order == order)
            | fail "missing branch"
          inspectLeaf leaf a b
  if (verify 13 data).isSome then fail "short fuel"
  let .fork go (.step arm tail) denied := script 0 | fail "expected spawn script"
  let wrongStep := Script.step go denied
  let wrongFork := Script.fork go (.fork arm tail tail) denied
  for bad in [script 1,script 2,wrongStep,wrongFork] do
    if (verify 14 (inputs bad)).isSome then fail "bad script"
  IO.println "Four grant pairs, nine orders and 64 seeded replays matched logs, IDs and results."
  IO.println "Rejected short fuel, a skipped retry ID, an incomplete refusal and two wrong script tags."
  IO.println "Matched 64 shifted oracle windows on the source cursor. Rejected two incomplete sets of seeds."
