import PayloadLedger

/-!
The direct caller allocates the argument buffers before entering the
table operation. Only a granted growth request adds a bucket buffer.
Use the original argument sizes and Core reports to predict the grants
in order, without reading allocation addresses or reported free sizes.
-/
namespace NativeProof.ArenaPlan
open PayloadFixture (arguments Arguments)
open PayloadLedger (buffers Buffers)
open TableReplay (inputs reports Input Report)
open ObservedHistory (Four four index)

def payloads (a : Arguments) : List (Nat × Nat) :=
  (a.1 :: a.2.toList).filter (fun p => p.1 != 0)

def growth (b : Buffers) (r : Report) : List (Nat × Nat) :=
  if r.error then [] else r.requests.map (fun n => (b.grant, n))

def schedule (rs : List Report) : List (List (Nat × Nat)) :=
  List.zipWith (fun a bs => payloads a ++ bs) arguments (List.zipWith growth buffers rs)

def grants := schedule reports

theorem replay :
    (TableReplay.replay HistoryTable.initial inputs).map schedule = some grants := by
  rw [TableReplay.confirmed]
  rfl

theorem ids : grants.map (List.map Prod.fst) = PayloadLedger.grants := by decide +kernel

theorem length : grants.length = 35 := by decide +kernel

theorem serials : grants.flatten.map Prod.fst = (List.range 50).map Nat.succ := by decide +kernel

theorem distinct : (grants.flatten.map Prod.fst).Nodup := by
  rw [serials]
  decide +kernel

theorem widths :
    arguments.flatMap payloads = PayloadFixture.entries.map (fun e => (e.1, e.2.length)) ∧
    ∀ p ∈ grants.flatten, 0 < p.2 ∧ p.2 ≤ 384 := by decide +kernel

theorem totals :
    let incoming := arguments.flatMap payloads
    let buckets := (List.zipWith growth buffers reports).flatten
    incoming.length = 43 ∧ (incoming.map Prod.snd).sum = 72 ∧
    buckets.length = 7 ∧ (buckets.map Prod.snd).sum = 864 ∧
    grants.flatten.length = 50 ∧ (grants.flatten.map Prod.snd).sum = 936 := by decide +kernel

-- Check every storage transition, including the cases with no grant.
-- At a successful growth the replaced allocation must be precisely
-- the old one for the bucket selected by the key.
private def setAt (v : Four Nat) (i : Fin 4) (n : Nat) : Four Nat :=
  four (fun j => if j = i then n else index v j)

def transition (storage capacity : Four Nat) (x : Input) (b : Buffers) (r : Report) : Bool :=
  let unchanged := decide (b.grant = 0 ∧ b.retired = [] ∧ b.storage = storage ∧ r.capacity = capacity)
  match r.requests with
  | [] => !r.error && unchanged
  | [n] =>
    let i := SearchRead.bucket x.key
    let old := index storage i
    let cap := max 1 (2 * index capacity i)
    decide (n = 48 * cap ∧ r.error = decide (x.failAt = 1)) &&
      if r.error then unchanged else
        decide (b.grant ≠ 0 ∧ b.retired = (if old = 0 then [] else [old]) ∧
          b.storage = setAt storage i b.grant ∧ r.capacity = setAt capacity i cap)
  | _ => false

def valid (storage capacity : Four Nat) : List Input → List Buffers → List Report → Bool
  | [], [], [] => true
  | x :: xs, b :: bs, r :: rs =>
    transition storage capacity x b r && valid b.storage r.capacity xs bs rs
  | _, _, _ => false

theorem transitions : valid ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ inputs buffers reports = true := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``replay
  checkNativeProofAxioms ``ids
  checkNativeProofAxioms ``length
  checkNativeProofAxioms ``serials
  checkNativeProofAxioms ``distinct
  checkNativeProofAxioms ``widths
  checkNativeProofAxioms ``totals
  checkNativeProofAxioms ``transitions

end NativeProof.ArenaPlan
