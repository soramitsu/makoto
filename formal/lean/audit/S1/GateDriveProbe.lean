import GateDrive
import DataBytes

/-! Check the additional host declaration hypothesis on the exact same
    release bytes as GateRawProbe and GateRawTypedProbe. -/
open Makoto.S1 Schema Raw.Full GateRaw HostLive
set_option autoImplicit false

private def failCheck {α : Type} (s : String) : IO α := throw (IO.userError s)

def main (args : List String) : IO Unit := do
  let [file] := args | failCheck "expected gate.json"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some tree := Raw.jsonAt (bytes.length+1) bytes | failCheck "invalid Core"
  unless Windows.CoreBytes.encode (bytes.length+1) tree == some (Raw.packQuick bytes) do
    failCheck "noncanonical Core"
  let some p := Schema.decode tree | failCheck "malformed program"
  let some g := p.fns[8]? | failCheck "missing predicate"
  let some random := p.fns[9]? | failCheck "missing host"
  unless p.package == "gate" && Drive.bodyless p && Machine.marked p GateLive.kind &&
      !Machine.marked p selectKind do failCheck "unrecognized host dispatch"
  let some (_,⟨.Random,1,9,[.buffer 0 [0],.scalar .Usize 1],some 0,[0]⟩) :=
    Machine.check p (frame first) GateLive.kind | failCheck "random call not ready"
  let fakeRandom := {random with body := some []}
  if Drive.bodyless {p with fns := p.fns.set 9 fakeRandom} then
    failCheck "accepted a random intrinsic with a body"
  let fakePredicate := {g with intrinsic := some (.Host .Random)}
  if Drive.bodyless {p with fns := p.fns.set 8 fakePredicate} then
    failCheck "accepted a host mark on the predicate"
  IO.println "gate: bodyless hosts and 2 dispatch refusals OK"
