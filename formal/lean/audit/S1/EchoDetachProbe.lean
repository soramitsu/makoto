import EchoDetach

open Makoto.S1 EchoDetach HostSpawn EchoSpawn
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (s : String) : IO α := throw (IO.userError s)

private def edit (q : Snapshot) (d : Nat) (x : Option Value) :=
  {q with slots := setSlot q.slots d x}

private def equal (s t : Snapshot) : Bool :=
  (List.range 50).all (fun i => samePayload (s.slots i) (t.slots i)) &&
    s.grants.workers == t.grants.workers && s.grants.cells.length == t.grants.cells.length &&
    (s.grants.cells.zip t.grants.cells).all fun (x,y) => same x y

private def verify (p : Schema.Program) (i : Nat) (stale : Bool) : IO Unit := do
  let a : Args := ⟨i,i+1,9,-2,19⟩
  let initial : Frame := fun
    | 21 => some (Value.num .u64 19)
    | 27 => some (Value.num .i64 (-2))
    | 38 => if stale then some (.record 3 []) else none
    | _ => none
  let q : Snapshot := ⟨EchoShared.install initial a.mu a.count,⟨[a.mu,a.count],[(2,7)]⟩⟩
  unless (prepare p q 9).isSome do bad "bad starting state"
  let next := i+4
  for result in [some next,none] do
    let parent := reply q (request q a) result
    let some (ticket,t) := EchoDetach.run p parent | bad "valid arm rejected"
    unless ticket == result && equal t (if result.isSome then q else failure q) &&
        (HostDetach.consume t 39).isNone && (dispatch t).isNone do bad "wrong task or residue"
    for invalid in [edit parent 35 none,edit parent 36 (some (.task 4)),
        edit parent 37 (some (.task 4)),edit parent 38 (some (.task 4)),edit parent 39 (some (.task 4))] do
      if (EchoDetach.run p invalid).isSome then bad "bad slot"
  let live := reply q (request q a) (some next)
  if (EchoDetach.run p {live with grants := q.grants}).isSome then bad "no grant"

def main (paths : List String) : IO Unit := do
  let [path] := paths | bad "expected echo.json"
  let some p := EchoLock.decode (← IO.FS.readBinFile path).data.toList | bad "bad Echo Core"
  unless EchoDetach.check p do bad "unrecognized detach or switches"
  let some f := p.fns[10]? | bad "missing main"
  let some d := p.fns[36]? | bad "missing detach"
  let change := fun g => {p with fns := p.fns.set 36 g}
  for alt in [change {d with effects := []},change {d with body := some []},
      change {d with params := []},change {d with ret := .Bool},change {d with intrinsic := none},
      change {d with locals := []},{p with types := []},{p with types := p.types.reverse}] do
    if EchoDetach.check alt then bad "invalid type or intrinsic"
  for i in [36:40] do
    let some v := f.locals[i]? | bad "missing result slot"
    let g := {f with locals := f.locals.set i {v with ty := .Bool}}
    if EchoDetach.check {p with fns := p.fns.set 10 g} then bad "bad binding"
  let some code := f.body | bad "no main"
  let some loop := code[21]? | bad "missing loop"
  let .While h test inv dec body flag := loop.kind | bad "wrong loop"
  let amend := fun i stmt =>
    let changed := {loop with kind := .While h test inv dec (body.set i stmt) flag}
    {p with fns := p.fns.set 10 {f with body := some (code.set 21 changed)}}
  for i in [15,16] do
    let some src := body[i]? | bad "missing switch"
    let .Switch (.Move d) arms := src.kind | bad "expected moved result"
    if EchoDetach.check (amend i {src with kind := .Switch (.Copy d) arms}) ||
        EchoDetach.check (amend i {src with kind := .Switch (.Move d) arms.reverse}) then
      bad "changed switch"
  let some src := body[16]? | bad "missing result switch"
  let .Switch arg [pass,err] := src.kind | bad "missing result arms"
  let [call] := pass.body | bad "missing detach"
  for k in [Schema.StmtKind.Call none (.Fn 36) [.Value (.Copy 39)] [],
      .Call none (.Fn 35) [.Value (.Move 39)] []] do
    let alt := {pass with body := [{call with kind := k}]}
    if EchoDetach.check (amend 16 {src with kind := .Switch arg [alt,err]}) then
      bad "invalid detach"
  for i in [1,7,42] do
    verify p i true
    verify p i false
  IO.println "Echo detach 6 workers and 6 refusals, 60 frame, 6 rights and 18 Core rejections"
