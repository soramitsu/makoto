import HistoryOwnership
import ObservedHistory

/-!
The C allocator assigns an identity to every newly allocated history node.
A reported ledger is reconstructed from that allocator stream and the Core
snapshot. Check every transition against the Lean ownership model.
-/
namespace NativeProof.ObservedOwnership
open GetAllocation HistoryRun HistoryOwnership ObservedHistory

deriving instance DecidableEq for NativeProof.HistoryOwnership.Ledger

def record (s : Snapshot) (serial : Nat) (live freed : List Nat) : Ledger :=
  ⟨serial, live.zip s.history, freed⟩

abbrev Report := List Nat × List Nat × List Nat × Ledger

def inspect (before : Snapshot) (l : Ledger) (cmd : Command) (fault : Nat) : Option Report := do
  let s := unpack before
  let r ← execute s fault cmd
  let next := advance l (event s cmd fault r.reply)
  let born := if next.issued = l.issued then [] else [next.issued]
  let freed := next.released.take (next.released.length - l.released.length)
  return (r.calls, born, freed, next)

@events@

end NativeProof.ObservedOwnership
