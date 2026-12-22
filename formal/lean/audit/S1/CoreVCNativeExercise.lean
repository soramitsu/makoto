import CoreVCNativePacket
open Makoto.S1.CoreVC.Native
open Example Example.Verified

def main : IO Unit := do
  let run := Verify.check kernel chosen 32 256
  let plans := proposal.plans
  unless run packet plans do throw (IO.userError "verifier refused packet")
  let first :: second :: tail := packet.receipts | throw (IO.userError "expected two receipts")
  let p :: ps := plans | throw (IO.userError "expected a plan")
  let edits : List (String × Verify.Packet × List Verify.Plan) := [
    ("Core trailing space", {packet with core := octets ++ [32]}, plans),
    ("Core zero", {packet with core := octets ++ [0]}, plans),
    ("rules", {packet with rules := 1}, plans),
    ("statement order", {packet with statements := packet.statements.reverse}, plans),
    ("base", {packet with base := []}, plans),
    ("dropped evidence", {packet with receipts := second :: tail}, plans),
    ("extra evidence", {packet with receipts := packet.receipts ++ [first]}, plans),
    ("duplicate", {packet with receipts := first :: first :: tail}, plans),
    ("swap", {packet with receipts := second :: first :: tail}, plans),
    ("digest", {packet with receipts := {first with digest := second.digest} :: second :: tail}, plans),
    ("evidence space", {packet with receipts := {first with bytes := first.bytes ++ [32]} :: second :: tail}, plans),
    ("dropped plan", packet, ps),
    ("extra plan", packet, plans ++ [p]),
    ("binder IDs", packet, {p with ids := []} :: ps),
    ("formula depth", packet, {p with depth := 0} :: ps),
    ("scheduler fuel", packet, {p with fuel := 0} :: ps),
    ("checker fuel", packet, {p with kernelFuel := 0} :: ps)]
  for (name,x,opts) in edits do
    if run x opts then throw (IO.userError ("accepted " ++ name))
  IO.println s!"Accepted {packet.core.length} Core bytes and {packet.receipts.length} receipts. Rejected {edits.length} changes."
