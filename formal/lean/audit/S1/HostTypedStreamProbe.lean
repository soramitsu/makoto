import HostTypedStreamCursors

/-! Compare arbitrary oracle prefixes with replay at the exact budget,
    on both cursors. Vary charge-free replies and depth. Include a
    returning body and a loop with no finite exit on the chosen oracle. -/
open Makoto.S1 Schema Cooperative Network Typed.Charge.Stream
set_option autoImplicit false
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

private def fail {α : Type} (s : String) : IO α := throw (IO.userError s)
private def codes : Codes Nat := ⟨0,1,2⟩
private def answer (mode turn : Nat) : Network.Answer Nat :=
  ⟨{condition := mode == 1 || (mode == 2 && turn % 3 == 1),failed := mode == 3},
    mode != 0,1,turn+1,8,Nat.add⟩

private def status : Network.Terminal Nat → Nat × Nat × Option Raw.Trap
  | .live => (0,0,none)
  | .returned v => (1,v,none)
  | .fault e => (2,0,some e)
  | .invalid => (3,0,none)
  | .deadlock => (4,0,none)

private def summary {C : Type} (s : Network.System C Nat) :=
  let x := s.pool
  (status x.stop,x.current.id,x.spent,x.seed,x.next,x.locks,x.now,x.log.length)

private def exercise (p : Program) (fid depth mode k : Nat) : IO Bool := do
  let seed := BitVec.ofNat 64 17
  let read := answer mode
  let n := 8*k+3
  let one := result Raw.source p depth codes fid seed read k
  let two := result Raw.machine p depth codes fid seed read k
  let wide := state Raw.machine p depth codes fid seed read n
  let yes := status one.pool.stop == status (.fault .steps)
  if (status one.pool.stop).1 == 0 || summary one != summary two then fail "halt or cursor"
  if yes != (decide (k < wide.pool.spent)) then fail "clock boundary"
  let changed := run Raw.machine p ⟨k,depth⟩ codes (Network.initial Raw.machine p fid seed)
    (history read n ++ history (answer (mode+1)) 7)
  if summary changed != summary one then fail "later answers"
  if yes then
    unless one.pool.spent == k+1 do fail "unpaid"
  else
    let raised := result Raw.machine p depth codes fid seed read (k+5)
    let least := result Raw.machine p depth codes fid seed read one.pool.spent
    unless summary one == summary raised && summary one == summary least do fail "unstable"
    if one.pool.spent > 0 then
      let early := result Raw.machine p depth codes fid seed read (one.pool.spent-1)
      unless status early.pool.stop == status (.fault .steps) do fail "early"
  return yes

def main (args : List String) : IO Unit := do
  let [root] := args | fail "inputs"
  let bs := (← IO.FS.readBinFile (System.FilePath.mk root / "echo.json")).data.toList
  let some p := Registry.check bs 64 10 | fail "Echo"
  let some f := p.fns[10]? | fail "entry"
  let stmt := fun (i : Nat) (kind : StmtKind) => (⟨kind,i,⟨0,i,i+1⟩⟩ : Stmt)
  let edit := fun body => {p with fns := p.fns.set 10 {f with body := some body}}
  let ret := stmt 90 (.Return none)
  let loop := stmt 91 (.While [] (.Copy 0) [] [] [] false)
  let mut spent := 0
  let mut total := 0
  for q in [p,edit [ret],edit [loop,ret]] do
    for depth in [0,1,8] do
      for mode in [:4] do
        for k in [0,1,2,7,19,32] do
          if ← exercise q 10 depth mode k then spent := spent+1
          total := total+1
  unless total == 216 && spent > 0 && spent < total do fail "coverage"
  IO.println s!"Checked {total} stream prefixes on two cursors, {spent} exhausted and {total-spent} stable."
