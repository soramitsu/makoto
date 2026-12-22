import CoreVCNativePacket
import CoreVCNativeOutcomes
open Makoto.S1.CoreVC.Native
open Example Example.Verified

def main : IO Unit := do
  let run := Auto.check kernel
  unless run packet do throw (IO.userError "verifier refused packet")
  let first :: second :: tail := packet.receipts | throw (IO.userError "expected two receipts")
  let edits : List (String × Verify.Packet) := [
    ("Core trailing space", {packet with core := octets ++ [32]}),
    ("Core zero", {packet with core := octets ++ [0]}),
    ("rules", {packet with rules := 1}),
    ("statement order", {packet with statements := packet.statements.reverse}),
    ("base", {packet with base := []}),
    ("dropped evidence", {packet with receipts := second :: tail}),
    ("extra evidence", {packet with receipts := packet.receipts ++ [first]}),
    ("duplicate", {packet with receipts := first :: first :: tail}),
    ("swap", {packet with receipts := second :: first :: tail}),
    ("digest", {packet with receipts := {first with digest := second.digest} :: second :: tail}),
    ("evidence space", {packet with receipts := {first with bytes := first.bytes ++ [32]} :: second :: tail}),
    ("empty Core", {packet with core := []}),
    ("empty statements", {packet with statements := []}),
    ("short evidence", {packet with receipts := {first with bytes := first.bytes.tail} :: second :: tail})]
  for (name,x) in edits do
    if run x then throw (IO.userError ("accepted " ++ name))
  IO.println s!"Accepted {packet.core.length} Core bytes and {packet.receipts.length} receipts. Rejected {edits.length} changes."
