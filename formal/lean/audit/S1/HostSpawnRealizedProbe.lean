import HostSpawnRealized
import EchoLockCore

/-! Apply the symbolic rule at Echo's actual spawn, with a projected local
    frame before the two moves. Exercise both replies and erased identity. -/
open Makoto.S1 Schema Raw Full Goal ThreadQuestions SpawnPost
set_option autoImplicit false

private def bad {α : Type} (why : String) : IO α := throw (IO.userError ("spawn " ++ why))

private def here (i : Nat) (t : Schema.Ty) := Term.var (.free i t)

private def initial (width : Nat) : Sym :=
  let slots := List.replicate width (none : Option Term)
  let slots := (slots.set 21 (some (here 0 (.Int .U64)))).set 27 (some (here 1 (.Int .I64)))
  let slots := (slots.set 32 (some (here 2 .Unit))).set 34 (some (here 3 .Unit))
  ⟨[⟨0,.Int .U64,.version 21 0⟩,⟨1,.Int .I64,.version 27 0⟩,
    ⟨2,.Unit,.version 32 0⟩,⟨3,.Unit,.version 34 0⟩],[.bin .eq (here 1 (.Int .I64)) (.int 17)],slots⟩

private def retained : Valuation
  | .free 0 _ => .int 1
  | .free 1 _ => .int 17
  | _ => .unit

private def projected (j : Option Tasks.TaskId) : Bool :=
  let ρ := valuation retained 4 j
  let z := eraseAnswer (HostSpawn.answer j)
  match j,z,ρ (.free 4 (.Option .Unit)),ρ (.free 1 (.Int .I64)) with
  | none,some (.node .none []),.node .none [],.node (.int 17) [] => true
  | some _,some (.node .some [.node .unit []]),.node .some [.node .unit []],.node (.int 17) [] => true
  | _,_,_,_ => false

open Makoto.S1.HostSpawn Makoto.S1.HostSpawn.Decoded Makoto.S1.SharedCells

private def mu : Handle := ⟨11,.mutex,2⟩
private def atom : Handle := ⟨13,.atomic,8⟩

private def state : Snapshot := ⟨fun
  | 21 => some (Makoto.S1.Value.num .u64 1)
  | 27 => some (Makoto.S1.Value.num .i64 17)
  | 32 => some (wrapped mu)
  | 34 => some (wrapped atom)
  | _ => none,⟨[mu,atom],[(3,4)]⟩⟩

private def edited (i : Nat) (v : Option Makoto.S1.Value) : Snapshot :=
  {state with slots := setSlot state.slots i v}

private def physical (p : Schema.Program) (f : Schema.Func) (σ : Sym)
    (vers : List Nat) (op : Schema.StmtKind) : IO Unit := do
  let run := HostSpawn.Decoded.check p f 4 vers σ
  let some (a,_) := run state op | bad "no dispatch"
  let child := worker a
  unless a.dst == 35 && a.tag == 14 && (child.slots 4).isNone &&
      samePayload (child.slots 0) (state.slots 27) && samePayload (child.slots 3) (state.slots 21) &&
      samePayload (child.slots 1) (state.slots 32) && samePayload (child.slots 2) (state.slots 34) &&
      child.grants.workers.isEmpty && (a.copies.map (·.id)) == [11,13] do bad "worker frame"
  for j in [none,some 2,some 19] do
    let after := reply state a j
    unless (after.slots 32).isNone && (after.slots 34).isNone &&
        samePayload (after.slots 21) (state.slots 21) && samePayload (after.slots 27) (state.slots 27) &&
        (after.slots 35).any (fun v => Makoto.S1.Value.same v (answer j)) &&
        after.grants.workers == (j.toList.map fun i => (i,14)) ++ [(3,4)] do bad "caller frame"
  let changes := [edited 32 none,edited 34 none,edited 32 (some (wrapped atom)),
    edited 34 (some (wrapped mu)),edited 27 (some (Makoto.S1.Value.num .u64 17)),
    edited 21 (some (Makoto.S1.Value.num .u64 (-1))),edited 35 (some .unit),
    {state with grants := ⟨[mu],[]⟩},{state with grants := ⟨[atom],[]⟩}]
  for q in changes do
    if (run q op).isSome then bad "altered capture accepted"
  let withConstant := Schema.StmtKind.Spawn 35 14
    [.Const (.Int "17" .I64),.Move 32,.Move 34,.Copy 21]
  let some (a',_) := run state withConstant | bad "constant argument"
  unless samePayload (a'.entry 0) (state.slots 27) do bad "constant value"
  if (run state (.Spawn 35 14 [.Copy 27,.Move 32,.Move 32,.Copy 21])).isSome then
    bad "repeated transfer accepted"
  IO.println "Spawn frames, handle grants, denial and two worker ids, scalar literal, 10 invalid inputs refused"

def main (paths : List String) : IO Unit := do
  let [path] := paths | bad "expected Echo"
  let some p := EchoLock.decode (← IO.FS.readBinFile path).data.toList | bad "decode"
  let some f := p.fns[10]? | bad "parent"
  let some code := f.body | bad "code"
  let some loop := code[21]? | bad "accept loop"
  let .While _ _ _ _ body _ := loop.kind | bad "loop kind"
  let some op := body[14]? | bad "statement"
  let .Spawn d target args := op.kind | bad "spawn"
  unless op.site == 54 do bad "site"
  let σ := initial f.locals.length
  let vers := (List.replicate f.locals.length 1).set d 9
  physical p f σ vers op.kind
  let some out := ThreadQuestions.spawn p f 4 vers σ d target args | bad "refused"
  let some τ := out.next | bad "missing successor"
  unless d == 35 && target == 14 && σ.low 4 && τ.low 5 && out.used == 1 &&
      out.exits.isEmpty && out.goals.isEmpty && out.vers[d]? == some 10 &&
      decide (τ.at d = some (variableAt 4)) && decide (τ.facts = σ.facts) &&
      decide (τ.binders = σ.binders ++ [⟨4,.Option .Unit,.version d 9⟩]) &&
      decide (τ.at 21 = σ.at 21) && decide (τ.at 27 = σ.at 27) &&
      (τ.at 32).isNone && (τ.at 34).isNone do bad "post-state"
  unless [none,some 2,some 19].all projected do bad "erasure"
  unless (eraseAnswer (.optional (some .unit))).isNone && (eraseAnswer (.task 2)).isNone do
    bad "malformed payload"
  unless (ThreadQuestions.spawn p f 4 vers σ 27 target args).isNone do bad "wrong result type"
  unless (ThreadQuestions.spawn p f 4 vers {σ with cur := σ.cur.set 34 none} d target args).isNone do
    bad "absent moved argument"
  unless (ThreadQuestions.spawn p f 4 vers σ d target (args.set 1 (.Copy 32))).isNone do
    bad "copied shared handle"
  unless (ThreadQuestions.spawn p f 4 [] σ d target args).isNone do bad "missing version"
  IO.println "Echo spawn at 54, two moves, two copies, denial and two grants, six controls rejected"
