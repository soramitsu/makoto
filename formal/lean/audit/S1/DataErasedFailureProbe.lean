import DataErasedCurrencyLimits
import DataErasedVarintLimits

open Makoto.S1 Schema Raw Full Goal Erased.Interleaved
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def observed (s : Calls.State) :=
  (s.live.fid,s.live.store.locals,s.live.store.retired,s.saved.map (·.fid),s.room)

private def reject (p : Program) (i : Nat) (args : List Value) (b : Budget) (n : Nat)
    (fault : Fault) : IO (Nat × Nat) := do
  let .rejected cause site ticks := Calls.enter p i args b n | failed s!"unexpected return {i}"
  unless cause == fault do failed s!"fault {repr cause} at {i} expected {repr fault}"
  return (site,ticks)

private def compare (p q : Program) (i : Nat) (args : List Value) (b : Budget)
    (n : Nat) (fault : Fault) : IO Unit := do
  let expected ← reject p i args b n fault
  for r in [q,Table.table q] do
    let result ← reject r i args b n fault
    unless result == expected do failed s!"location {i}"

private def sweep (p q : Program) (i : Nat) (args : List Value) : IO Nat := do
  let .success out := Calls.enter p i args ⟨2000,40⟩ 3000 | failed s!"initial {i}"
  let depth := (out.history.map (·.saved.length)).max?.getD 0 + 1
  let ticks := out.state.ticks
  let work := out.history.length
  let b : Budget := ⟨ticks,depth⟩
  let .success atLimit := Calls.enter p i args b work | failed s!"exact {i}"
  for r in [q,Table.table q] do
    let .success test := Calls.enter r i args b work | failed s!"projected {i}"
    unless test.value == atLimit.value && test.history.map observed == atLimit.history.map observed
        && test.state.ticks == atLimit.state.ticks do failed s!"trace {i}"
  for n in [:work] do compare p q i args b n .limit
  for t in [:ticks] do compare p q i args ⟨t,depth⟩ work .limit
  for d in [:depth] do compare p q i args ⟨ticks,d⟩ work .limit
  return work+ticks+depth

def main (args : List String) : IO Unit := do
  let [amount,prost] := args | failed "expected amount and prost Core"
  let some p := Erased.read (← IO.FS.readBinFile amount).data.toList | failed "amount"
  let some q := Erased.read (← IO.FS.readBinFile prost).data.toList | failed "prost"
  let a := Table.retain p Erased.Currency.keep
  let b := Table.retain q Erased.Varint.keep
  let price := Erased.Currency.arguments 1200 [1,2,3,4,5]
  let put := Erased.Varint.Public.putArgs [0,0] 0 128
  let read := Erased.Varint.Public.readArgs [128,1] 2 0 true
  let n ← sweep p a 10 price
  let m ← sweep q b 7 put
  let k ← sweep q b 8 read
  compare p a 10 (Erased.Currency.arguments 1200 [1,2,3,4]) ⟨500,20⟩ 1000 .bounds
  compare q b 7 (Erased.Varint.Public.putArgs [0] 0 128) ⟨500,20⟩ 1000 .bounds
  let lost := Table.retain p (fun i => i == 10)
  let _ ← reject lost 10 price ⟨2000,40⟩ 3000 .invalid
  if (Table.inspect Erased.Currency.rule lost Erased.Currency.level 64).isSome then
    failed "masked reachable callee admitted"
  IO.println s!"3 returns, {n+m+k} resource failures, 2 bounds errors and 1 invalid projection checked"
