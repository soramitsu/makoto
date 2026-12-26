import GateLive
import DataBytes
open Makoto.S1 HostLive GateLive Raw.Full

private def failCheck {α} (s : String) : IO α := throw (IO.userError s)

def main (args : List String) : IO Unit := do
  let [file] := args | failCheck "expected gate.json"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some tree := Raw.jsonAt (bytes.length+1) bytes | failCheck "invalid Core"
  unless Windows.CoreBytes.encode (bytes.length+1) tree == some (Raw.packQuick bytes) do
    failCheck "noncanonical Core"
  let some p := Schema.decode tree | failCheck "malformed program"
  let some f := p.fns[5]? | failCheck "missing draw"
  let some (init::_) := f.body | failCheck "no draw body"
  let some before := Raw.Full.init p f [] | failCheck "unusable initial frame"
  let .ok update := Raw.Full.perform f before init.kind | failCheck "first local not prepared"
  let s := update.data
  unless Raw.Full.typed p f s do failCheck "untyped initial frame"
  let some ⟨.Random,1,9,[.buffer 0 [0],.scalar .Usize 1],some 0,[0]⟩ :=
    HostLive.prepare p f s kind | failCheck "missing gate premise"
  let obs : Host.Observe Inputs := fun _ _ => []
  let w := Effects.World.finite [some 9]
  let run := GateLive.run p f obs s w
  for n in [0,1,3,256] do
    let rs := List.replicate n GateLoop.zeroReply
    let some (out,u,.waiting) := run rs | failCheck "expected to wait"
    unless u.history == List.replicate n Effect.rand && Raw.Full.typed p f out &&
        (if n == 0 then (values out).isNone else values out == some (0,0)) do
      failCheck "wrong waiting state"
    let some (last,v,.returned 255 [⟨1,[]⟩]) := run (rs ++ [⟨-4095,[4]⟩,⟨0,[255]⟩,⟨1,[]⟩])
      | failCheck "wrong final status"
    unless v.history == List.replicate (n+2) Effect.rand && Raw.Full.typed p f last &&
        values last == some (0,255) && s.inventory == last.inventory && s.tickets == last.tickets do
      failCheck "wrong returned state"
  let some (err,_,.waiting) := run [⟨-1,[200]⟩] | failCheck "unexpected nonzero error return"
  unless values err == some (-1,200) do failCheck "error byte ignored"
  for bad in [⟨1,[1]⟩,⟨-4096,[1]⟩,⟨-1,[]⟩,⟨0,[1,2]⟩] do
    unless (run [GateLoop.zeroReply,bad]).isNone do failCheck "bad reply accepted"
  IO.println "gate: initial store, 9 successful runs and 4 refusals OK"
