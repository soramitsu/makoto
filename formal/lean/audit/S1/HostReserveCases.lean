import HostReserveRun
import HostBoxTrial

/- Exercise transfer of exclusive vector storage and nested owners
   into and out of a real call. -/
open Makoto.S1 Schema Raw Full HostBox
set_option autoImplicit false

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private def target (p : Schema.Program) (name : String) : IO (Func × Nat) := do
  let some pair := p.fns.zipIdx.find? (fun (f,_) => f.name.modName == "main" && f.name.name == name)
    | failCase s!"missing {name}"
  return pair

private def obs : HostBox.Obs := fun _ _ => []
private def fuel := 64
private def clock : HostLive.Site := ⟨.UnixSeconds,0,0,[],none,[]⟩

private def request (id : Nat) (z : Int) (valid : Ty.i64.Fits z) (initial box grow : Bool)
    (amount : Nat) : HostBox.Request obs :=
  ⟨id,[number amount .Usize],⟨50,2⟩,fuel,
    (fun i => if i == 9 then initial else if i == 10 then box else grow),9,
    Trial.tape obs z valid,Effects.World.finite [],Calls.noInput⟩

private def input := Value.node (.vec (some 40) 2) [.node .some [boxed 70 (number 11 .I64)]]

private def maximum : Nat := 18446744073709551615
private def asked (amount : Nat) : Bool := amount == 2 || amount == 7
private def capacity (amount : Nat) := if amount == 2 then 4 else 8

private def nested (result : HostBox.Result obs) (initial box grow : Bool) (n : Nat) : IO Unit := do
  let .success out := result | failCase "rejected caller"
  let m := out.memory
  let grown := asked n && grow
  let element := if box then Value.node .some [boxed 2 (number 41 .I64)] else Value.node .none []
  let storage := if grown then 2 + box.toNat else 1
  let cap := if grown then capacity n else 2
  let vector := if initial then Value.node (.vec (some storage) cap) [element]
                else Value.node (.vec none 0) []
  let count := if initial then 1 + box.toNat + grown.toNat else 0
  let next := if initial then 11 + (asked n).toNat else 10
  let retired := if initial && grown then [1] else []
  unless out.value == vector && m.next == next && m.stock == List.range' (count+1) (fuel-count) &&
      m.host.calls.live.store.retired == retired && m.host.calls.live.store.ids.isEmpty &&
      m.host.calls.saved.isEmpty && m.host.calls.room == 1 && out.state.saved.isEmpty &&
      out.state.ticks == (if initial then 15 else 6) &&
      m.host.world.history == (if initial then [.time] else []) &&
      (m.host.tape 0 clock).val.status == (if initial then 17 else 41) do
    failCase s!"wrong vector result {initial}/{box}/{grow}/{n}"

private def direct (result : HostBox.Result obs) (grant : Bool) (n : Nat) : IO Unit := do
  let .success out := result | failCase "rejected callee"
  let m := out.memory
  let grown := asked n && grant
  let storage := if grown then 71 else 40
  let cap := if grown then capacity n else 2
  let vector := Value.node (.vec (some storage) cap) input.children
  let result := n ≤ 1 || grown
  unless out.value == bit result && m.next == 9 + (asked n).toNat &&
      m.stock == List.range' (71+grown.toNat) (fuel-grown.toNat) &&
      m.host.calls.live.store.locals[0]? == some vector &&
      m.host.calls.live.store.retired == (if grown then [40] else []) &&
      m.host.calls.live.store.ids == [storage,70] && m.host.calls.saved.isEmpty &&
      out.state.saved.isEmpty && m.host.calls.room == 1 && out.state.ticks == 2 &&
      m.host.world.history.isEmpty && (m.host.tape 0 clock).val.status == 41 do
    failCase s!"wrong exclusive vector result {grant}/{n}"

private def refused (r : HostBox.Result obs) (want : Raw.Full.Fault) : IO Unit := do
  let .rejected why _ _ := r | failCase "expected refusal"
  unless why == want do failCase s!"expected {reprStr want}, got {reprStr why}"

def main (args : List String) : IO Unit := do
  let [file] := args | failCase "expected Core input"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some p := decodeAll bytes | failCase "canonical Core required"
  let (caller,j) ← target p "run"
  let (callee,i) ← target p "grow"
  let trial := request j 41 (by decide) true true true 2
  nested (HostReserve.entry bytes trial) true true true 2
  for n in [0,1,2,7,maximum] do
    for first in [true,false] do
      let child := request i 41 (by decide) first false false n
      direct (HostReserve.enter p {child with args := [input,number n .Usize]}) first n
      for box in [true,false] do
        for grow in [true,false] do
          let a := request j 41 (by decide) first box grow n
          nested (HostReserve.enter p a) first box grow n
  let replace := fun k g => {p with fns := p.fns.set k g}
  refused (HostReserve.enter (replace i {callee with effects := []}) trial) .invalid
  refused (HostReserve.enter (replace j {caller with effects := [.Time]}) trial) .invalid
  refused (HostReserve.enter (replace j {caller with effects := [.Alloc]}) trial) .invalid
  refused (HostReserve.enter p {trial with budget := ⟨50,1⟩}) .limit
  refused (HostReserve.enter p {trial with budget := ⟨2,2⟩}) .limit
  refused (HostReserve.enter p {trial with fuel := 2}) .limit
  refused (HostReserve.enter p {trial with args := [bit false]}) .invalid
  refused (HostReserve.entry [] trial) .invalid
  IO.println "40 nested and 10 exclusive vector runs, byte entry and 8 refusals passed"
