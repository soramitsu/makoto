import HostHeapStaticVec

/-! Run the reservation in grow with an actual suspended caller. The
    source of the vector contains a nested boxed element. -/
open Makoto.S1 Schema Raw Full HostBox HostReserve.StaticVec
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : HostBox.Obs := fun _ _ => []
private def tape : HostLive.Machine.Tape obs := fun _ a => Host.fallback obs a.call a.initial
private def payload := [Value.node .some [boxed 70 (number 11 .I64)]]
private def vector := Value.node (.vec (some 40) 2) payload

private def trial (p : Schema.Program) (caller child : Func) (call reserve ret : StmtKind)
    (amount : Nat) (yes : Bool) : IO Unit := do
  let some initStore := Calls.prepare p caller [number amount .Usize] | failCase "caller"
  let s := {initStore with locals := initStore.locals.set 2 vector}
  let calls := Calls.boot caller 6 s ⟨100,2⟩
  let .ok openCall := Calls.perform p calls call | failCase "exclusive call"
  let m := openCall.data
  unless m.live.fid == 5 && m.saved.length == 1 && m.room == 0 &&
      m.live.store.locals[0]? == some vector && Calls.shape p m do failCase "suspended caller"
  let .Call (some l) (.Fn i) [.Mut ⟨j,[]⟩,.Value o] [] := reserve | failCase "reserve operands"
  let some z := check p child (Static.begin child) l i j o | failCase "static"
  unless Calls.gentle child reserve && storage m.live.store j &&
      z.ready ⟨j,[]⟩ && z.ready ⟨l,[]⟩ && z.may j && !z.may l do failCase "transfer flags"
  let some a := HostReserve.prepare p m reserve | failCase "operand extraction"
  unless a.n == amount && a.width == 8 && a.root == 0 && a.dst == 2 do failCase "input"
  let oracle : Oracle := fun k => k == 8 && yes
  let mem : Memory obs := ⟨⟨m,Effects.World.finite [],tape⟩,8,[71,72]⟩
  let .ok out := HostReserve.perform oracle p mem reserve | failCase "reserve"
  let charged := amount > 1 && amount + 1 ≤ Heap.limit 8
  let grown := charged && yes
  let granted := amount ≤ 1 || grown
  let cap := if grown then max 4 (amount + 1) else 2
  let ident := if grown then 71 else 40
  let after := out.data.host.calls
  let expected := Value.node (.vec (some ident) cap) payload
  unless after.live.store.locals[0]? == some expected &&
      after.live.store.locals[2]? == some (bit granted) && after.live.store.ids == [ident,70] &&
      after.live.store.retired == (if grown then [40] else []) && after.saved.length == 1 &&
      storage after.live.store j && Calls.shape p after &&
      out.data.next == 8 + charged.toNat && out.data.stock == (if grown then [72] else [71,72]) &&
      out.data.host.world.history.isEmpty do failCase "response"
  unless (check p child z l i j o).isSome && (HostReserve.prepare p after reserve).isSome do
    failCase "repeat"
  let .ok answer := Calls.perform p after ret | failCase "resume"
  let back := answer.data
  unless back.live.fid == 6 && back.live.store.locals[2]? == some expected &&
      back.live.store.locals[9]? == some (bit granted) && back.saved.isEmpty &&
      back.room == 1 && Calls.shape p back do failCase "returned vector"
  let .error .limit := HostReserve.perform oracle p {mem with stock := []} reserve
    | failCase "stock limit"

private def controls (p : Schema.Program) (f : Func) (reserve : StmtKind) : IO Unit := do
  let .Call (some l) (.Fn i) [.Mut ⟨j,[]⟩,.Value o] [] := reserve | failCase "shape"
  let st := Static.begin f
  if (check p f st l i j (.Move 1)).isSome ||
      (check p f {st with whole := st.whole.set j false} l i j o).isSome ||
      (check p {f with effects := []} st l i j o).isSome ||
      (check p f st j i j o).isSome then failCase "malformed static edge"
  let some base := Calls.prepare p f [vector,number 2 .Usize] | failCase "counterexample input"
  for v in [Value.node (.vec none 2) payload,Value.node (.vec (some 40) 0) []] do
    let s := {base with locals := base.locals.set j v}
    let m := Calls.boot f 5 s ⟨100,2⟩
    unless Calls.shape p m && !storage s j && (HostReserve.prepare p m reserve).isNone do
      failCase "inconsistent allocation name"
  for dst in [j,l] do
    let s := {base with tickets := [⟨j,[],dst,1,0⟩]}
    if (HostReserve.prepare p (Calls.boot f 5 s ⟨100,2⟩) reserve).isSome then failCase "ticket"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected vector Core"
  let some p := decodeAll (← IO.FS.readBinFile path).data.toList | failCase "canonical Core"
  let some child := p.fns[5]? | failCase "grow"
  let some caller := p.fns[6]? | failCase "run"
  let some [reserve,ret] := child.body | failCase "grow body"
  let some code := caller.body | failCase "run body"
  let some stmt := code[4]? | failCase "branch"
  let .If _ body _ := stmt.kind | failCase "caller body"
  let some edge := body[5]? | failCase "nested call"
  unless edge.site == 10 do failCase "call location"
  for amount in [0,1,2,7,18446744073709551615] do
    for yes in [true,false] do trial p caller child edge.kind reserve.kind ret.kind amount yes
  controls p child reserve.kind
  IO.println "Static reserve, 10 exclusive calls and returns, 10 stock limits, 8 edits rejected"
