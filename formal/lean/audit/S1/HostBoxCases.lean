import HostBoxTrial

/- The callee boxes a signed response. The caller attempts to box the
   returned option, retiring the inner owner if the second draw fails. -/
open Makoto.S1 Schema Raw Full HostBox
set_option autoImplicit false

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private def target (p : Schema.Program) (name : String) : IO (Func × Nat) := do
  let some pair := p.fns.zipIdx.find? (fun (f,_) => f.name.modName == "main" && f.name.name == name)
    | failCase s!"missing {name}"
  return pair

private def obs : HostBox.Obs := fun _ _ => []
private def budget : Budget := ⟨30,2⟩
private def fuel := 32
private def clock : HostLive.Site := ⟨.UnixSeconds,0,0,[],none,[]⟩

private def request (id : Nat) (z : Int) (valid : Ty.i64.Fits z) (first second : Bool)
    (b : Budget := budget) (count : Nat := fuel) : HostBox.Request obs :=
  ⟨id,[],b,count,(fun i => if i == 9 then first else second),9,Trial.tape obs z valid,
    Effects.World.finite [],Calls.noInput⟩

private def complete (bytes : List UInt8) (id : Nat) (z : Int) (valid : Ty.i64.Fits z)
    (one two : Bool) : IO Unit := do
  let result := HostBox.entry bytes (request id z valid one two)
  let .success out := result | failCase "mixed execution rejected"
  let first := if one then Value.node .some [boxed 1 (number z .I64)] else Value.node .none []
  let result := if two then Value.node .some [boxed (1 + one.toNat) first] else Value.node .none []
  let retired := if one && !two then [1] else []
  let count := one.toNat + two.toNat
  let m := out.memory
  unless out.value == result && m.next == 11 && m.stock == List.range' (count+1) (fuel-count) &&
      m.host.calls.live.store.retired == retired && m.host.calls.live.store.ids.isEmpty &&
      m.host.calls.saved.isEmpty && m.host.calls.room == 1 &&
      m.host.world.history == [.time] && (m.host.tape 0 clock).val.status == 17 &&
      out.state.saved.isEmpty && out.state.ticks == 7 do
    failCase s!"changed mixed state for {z} with {one}, {two}"

private def refused (r : HostBox.Result obs) (want : Raw.Full.Fault) : IO Unit := do
  let .rejected why _ _ := r | failCase "expected refusal"
  unless why == want do failCase s!"expected {reprStr want}, got {reprStr why}"

def main (args : List String) : IO Unit := do
  let [file] := args | failCase "usage: lean --run HostBoxCases.lean mixed.json"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some p := decodeAll bytes | failCase "canonical Core required"
  let (outer,j) ← target p "relay"
  for one in [false,true] do
    for two in [false,true] do
      complete bytes j 41 (by decide) one two
      complete bytes j (-1) (by decide) one two
  let (inner,i) ← target p "allocate"
  let replace := fun n g => {p with fns := p.fns.set n g}
  let trial := request j 41 (by decide) true true
  refused (HostBox.enter (replace i {inner with effects := [.Time]}) trial) .invalid
  refused (HostBox.enter (replace i {inner with effects := [.Alloc]}) trial) .invalid
  refused (HostBox.enter (replace j {outer with effects := [.Time]}) trial) .invalid
  refused (HostBox.enter p {trial with budget := ⟨30,1⟩}) .limit
  refused (HostBox.enter p {trial with budget := ⟨4,2⟩}) .limit
  refused (HostBox.enter p {trial with budget := ⟨30,0⟩}) .limit
  refused (HostBox.enter p {trial with fuel := 4}) .limit
  refused (HostBox.enter p {trial with args := [bit false]}) .invalid
  refused (HostBox.entry [] trial) .invalid
  IO.println "8 mixed runs and 9 rejection controls passed"
