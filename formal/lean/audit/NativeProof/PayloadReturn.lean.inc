import PayloadStep
import PayloadReply

/-!
Use the returned descriptor at the same point as the direct C caller.
First check and release a borrowed query, then read and drop the old
value. A missing result and a present zero-capacity vector are distinct.
-/
namespace NativeProof.PayloadReturn
open PayloadC (Raw)
open PayloadFlow (Log)
open PayloadPool (Owns drain)
open PayloadRead (inventory)
open GrowHeap (Heap)
open TableABI (Stored)
open TableArena (Blocks Covers)
open TableReplay (Input capture)
open TableHeap (Data)
open HistoryTable (Sound TableState TableRun keyOK)
open GetAllocation (Bytes)

def query (x : Input) (d : Data) : List Raw :=
  if x.value.isNone then [d.key] else []

def releaseQuery (pool : Heap) (x : Input) (d : Data) : Option Heap := do
  if x.value.isSome then return pool
  let k ← TableABI.read pool d.key
  guard (k = x.key)
  PayloadC.drop_key pool d.key

def readOld (pool : Heap) : Option Raw → Option (Option Bytes)
  | none => some none
  | some d => (TableABI.read pool d).map some

def receive (pool : Heap) (x : Input) (d : Data) (l : Log) : Option (Heap × Option Bytes) := do
  let mid ← releaseQuery pool x d
  let old ← readOld mid l.previous
  let after ← drain mid l.previous.toList
  return (after, old)

variable {bank pool h : Heap} {bs : Blocks} {t : TableState} {later : List Raw}
  {x : Input} {d : Data} {l : Log} {r : TableRun}

theorem order (t : TableState) (bs : Blocks) (x : Input) (d : Data) :
    let log := (PayloadPredict.next t (PayloadBalance.view bs) x d).2
    log.caller = query x d ++ log.previous.toList := by
  dsimp only [PayloadPredict.next]
  cases h : SearchRead.find (t.buckets (SearchRead.bucket x.key)) x.key <;>
    cases v : x.value <;> simp [PayloadFlow.edit, query, v] <;> split <;> rfl

theorem readable {a : Option Raw} {v : Option Bytes} (valid : Option.Rel (Stored bank) v a)
    (live : Owns bank pool (a.toList ++ later)) : readOld pool a = some v := by
  cases a with
  | none => cases valid; rfl
  | some raw =>
    cases v with
    | none => cases valid
    | some bytes =>
      have atRead := PayloadPool.current live (show raw ∈ _ from List.mem_cons_self ..)
        (Option.rel_some_some.mp valid)
      simp [readOld, (TableABI.decodes atRead).1]

theorem checked_query (key : Stored bank x.key d.key)
    (live : Owns bank pool (query x d ++ later)) :
    releaseQuery pool x d = drain pool (query x d) := by
  cases v : x.value with
  | some _ => simp [releaseQuery, query, v, drain]
  | none =>
    have mem : d.key ∈ query x d ++ later := by simp [query, v]
    have checked := TableABI.decodes (PayloadPool.current live mem key)
    simp [releaseQuery, query, v, checked.1, guard, PayloadC.key, drain]

theorem handoff (sound : Sound t) (valid : keyOK x.key)
    (before : Covers (BucketLayout.pair (Stored bank)) h bs t)
    (called : TableC.invoke t x.key x.value (decide (x.failAt = 1)) = some r)
    (key : Stored bank x.key d.key)
    (pred : (PayloadPredict.next t (PayloadBalance.view bs) x d).2 = l)
    (live : Owns bank pool (l.caller ++ later))
    {after : Heap} (released : drain pool l.caller = some after) :
    l.error = (capture r).error ∧ receive pool x d l = some (after, (capture r).previous) := by
  have reply := PayloadReply.reply (d := d) sound valid before called
  have split := order t bs x d
  dsimp only at reply split
  rw [pred] at reply split
  rw [split, List.append_assoc] at live
  obtain ⟨mid, done, owned, _⟩ := PayloadPool.consume live
  have old := readable reply.2.1 owned
  rw [split, PayloadPool.drain_append, done, Option.bind_some] at released
  refine ⟨reply.1, ?_⟩
  simp only [receive, checked_query key live, done, Option.bind_eq_bind, Option.bind_some, old, released]
  rfl

run_cmd do
  checkNativeProofAxioms ``order
  checkNativeProofAxioms ``readable
  checkNativeProofAxioms ``checked_query
  checkNativeProofAxioms ``handoff

end NativeProof.PayloadReturn
