import DataStreamFixture

/-! Vary the number and order of reads, the selected slot, both
    execution engines and each of the independent resource limits.
    Every structural edit is re-encoded into canonical Core. -/
open Makoto.S1 Schema Raw Full Calls Series
open Series.Demo (builtin slot call reader program bytes sparse location)
set_option autoImplicit false
set_option maxRecDepth 65536

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Read sequence " ++ msg))

private def obs : HostBox.Obs := fun _ _ => [91]

private def stream (seed : Nat) : Oracle := fun i =>
  if (i+seed) % 4 == 0 then none
  else if (i+seed) % 4 == 1 then some 255
  else some (UInt8.ofNat (i*13+seed))

private def request (input : Oracle) (b : Budget) (n : Nat) : HostBox.Request obs :=
  ⟨1,[],b,n,(fun i => i % 2 == 0),71,
    fun _ a => Host.fallback obs a.call a.initial,
    ⟨fun _ => some 61,5,[10],[7],[.time]⟩,input⟩

private def compare (bs : List UInt8) (p : Schema.Program) (slots : List Nat) (selected : Nat)
    (seed : Nat) : IO Unit := do
  let input := stream seed
  let cost := slots.length+1
  let small : Budget := ⟨cost,1⟩
  let plain := fun b n => Calls.enter p 1 [] b n input
  let mixed := fun b n => HostReserve.enter p (request input b n)
  let .success out := plain small cost | bad "ordinary call"
  let .success host := mixed small cost | bad "allocator call"
  unless out.value == byteValue (input selected) && host.value == out.value &&
      out.state.ticks == cost && host.state.ticks == cost &&
      out.history.length == cost && host.history.length == cost do bad "result or cost"
  for (j,i) in slots.zipIdx do
    let some current := out.history[i]? | bad "incomplete trace"
    let expected := some (byteValue (input i))
    unless current.live.store.locals[j]? == expected &&
        current.input 0 == input (i+1) &&
        out.memory.live.store.locals[j]? == expected &&
        host.memory.host.calls.live.store.locals[j]? == expected do bad "destination"
  for i in [:4] do
    unless out.memory.input i == input (slots.length+i) &&
        host.memory.host.calls.input i == input (slots.length+i) do bad "suffix"
  for m in host.history do
    unless m.next == 71 && m.stock == List.range' 1 cost &&
        m.host.world.cursor == 5 && m.host.world.stdout == [10] &&
        m.host.world.stderr == [7] && m.host.world.history == [.time] do bad "host effects"
  for (depth,steps,n) in [(0,cost,cost),(7,cost-1,cost+3),(7,cost+3,cost-1),(1,0,0)] do
    let .rejected .limit i k := plain ⟨steps,depth⟩ n | bad "missed ordinary cutoff"
    let .rejected .limit j m := mixed ⟨steps,depth⟩ n | bad "missed allocator cutoff"
    unless i == j && k == m do bad "different cutoff"
  if seed == 0 then
    let .success a := streamedEntry bs 1 [] ⟨cost+9,3⟩ (cost+7) input | bad "ordinary bytes"
    let .success b := HostReserve.entry bs (request input ⟨cost+9,3⟩ (cost+7)) |
      bad "allocator bytes"
    unless a.value == out.value && b.value == out.value && a.history.length == cost &&
        b.memory.host.calls.room == 2 do bad "larger budget"

private def exercise (count : Nat) (slots : List Nat) (selected : Nat) : IO Unit := do
  let some k := slots[selected]? | bad "test index"
  let bs := bytes (program (reader count slots k)) 1024
  let some (p,plan) := Series.verify bs | bad s!"rejected {slots.length} reads"
  unless plan.fid == 1 && plan.slots == slots && plan.result == k do bad "wrong plan"
  if slots.length > 256 then
    unless (Raw.decode bs).isNone do bad "fixed decoder unexpectedly admitted long input"
  for i in [:4] do compare bs p slots selected i

private def controls : IO Nat := do
  let f := reader 5 [2,0,4] 0
  let code := f.body.getD []
  let edit := fun k => program {f with body := some (code.set 0 ⟨k,0,location⟩)}
  let change := fun d => program {f with locals := f.locals.set 2 d}
  let mods : List Schema.Program :=
    [{sparse with entry := none},{sparse with entry := some 0},
     program (reader 5 [] 0),program (reader 5 [2,0,4] 3),program (reader 5 [2,0,6] 0),
     program (reader 5 [2,0,2] 0),program {f with params := [⟨0,.Value⟩]},
     program {f with effects := []},program {f with mayDiverge := true},
     program {f with body := none},program {f with ret := .Int .U8},
     program {f with body := some (code ++ [call 4 3])},
     edit (.Call none (.Fn 0) [] []),edit (.Call (some 2) (.Fn 1) [] []),
     edit (.Call (some 2) (.Fn 0) [.Value (.Copy 1)] []),
     edit (.Call (some 2) (.Fn 9) [] []),edit (.Return none),
     change {(slot 2) with ty := .Int .U8},change {(slot 2) with ghost := true},
     change {(slot 2) with isMutable := true},
     program f {builtin with intrinsic := some .Println},program f {builtin with effects := []},
     program f {builtin with name := ⟨"other","read_byte"⟩},
     program f {builtin with span := location},program f {builtin with body := some []}]
  for (p,i) in mods.zipIdx do
    let bs := bytes p
    unless (Goal.Subset.readCore bs).isSome do bad s!"bad encoding of control {i}"
    unless (Series.verify bs).isNone do bad s!"accepted edit {i}"
  let invalid := bytes {sparse with entry := some 7}
  unless (Raw.jsonAt 256 invalid).isSome && (Goal.Subset.readCore invalid).isNone &&
      (Series.verify invalid).isNone do bad "entry outside the function table"
  let source := bytes sparse
  for bs in [[],source.drop 1,source.take (source.length-1),source ++ [32],source ++ [48]] do
    unless (Series.verify bs).isNone do bad "accepted malformed input"
  return mods.length

def main : IO Unit := do
  exercise 1 [0] 0
  exercise 5 [2,0,4] 1
  exercise 8 [7,0,6,1,5,2,4] 0
  exercise 32 (List.range 31).reverse 30
  exercise 257 (List.range 257).reverse 128
  let edits ← controls
  IO.println s!"Readers checked 20 streams through 257 reads, 80 cutoffs and 5 larger budgets. Refused {edits} Core edits, an invalid entry and 5 byte controls."
