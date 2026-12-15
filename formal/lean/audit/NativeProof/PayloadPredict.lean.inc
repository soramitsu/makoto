import PayloadFlow

/-!
Advance a descriptor-only shadow table by the search result computed
from the previous verified logical report. No input reports supply
descriptor identities. Keep those from the prior shadow step.
-/
namespace NativeProof.PayloadPredict

abbrev Chains := Fin 4 → List PayloadEdits.Pair

def next (t : HistoryTable.TableState) (bs : Chains) (x : TableReplay.Input) (d : TableHeap.Data) :
    Chains × PayloadFlow.Log :=
  let i := SearchRead.bucket x.key
  let pos := SearchRead.find (t.buckets i) x.key
  let ok := (HistoryTable.space (t.buckets i).length (t.capacity i) true (decide (x.failAt = 1))).ok
  let r := PayloadFlow.edit x d (bs i) pos ok
  (fun j => if j = i then r.1 else bs j, r.2)

def run (supply : TableHistory.Supply) (n : Nat) (t : HistoryTable.TableState) (bs : Chains) :
    List TableReplay.Input → List TableReplay.Report → Option (List (Chains × PayloadFlow.Log))
  | [], [] => some []
  | x :: xs, r :: rs => do
    let head := next t bs x (supply n x)
    let tail ← run supply (n+1) (TableReplay.decode r) head.1 xs rs
    return head :: tail
  | _, _ => none

end NativeProof.PayloadPredict
