import DeferredEntry
import DeferredFast
import DeferredSlow
import DeferredStores

/-!
Specialize the batch and byte-view theorems to the decoded symbol.
Each return or backedge is obtained by interpreting instructions. At a
backedge only the checked live state is carried to the next path.
The caller here is a specification of chunking, with a Nat prefix count.
-/
namespace NiuePay.A64.Deferred.Linked
open NiuePay.Batch
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def entry : Entry := fun n s => (enter code n s).map Stop.cut
def fast : Fast := fun n s d i r => (fastPath code n s d i r).map Stop.cut
def slow : Slow := fun n d i r => (slowPath code n d i r).map Stop.cut

theorem start (n : Lengths) (s : Totals) :
    entry n s = some (entrySpec n s) := by
  rw [entry, entryEq, Option.map_some, recover]

theorem guarded (n : Lengths) (s d : Totals) (i : Word) (r : Row) (_ : i < n.kind) :
    fast n s d i r = some (fastSpec n s d i r) := by
  rw [fast, fastEq, Option.map_some, recover]

theorem checked (n : Lengths) (d : Totals) (i : Word) (r : Row) (_ : i < n.kind) :
    slow n d i r = some (slowSpec n d i r) := by
  rw [slow, slowEq, Option.map_some, recover]

def call := execute entry fast slow

theorem agreement (n : Lengths) (s : Totals) (rows : List Row)
    (size : n.valid → rows.length = n.kind.toNat) :
    call n s rows = DeltaTotal.run n s rows :=
  Deferred.agreement entry fast slow start guarded checked n s rows size

theorem batch (n : Lengths) (s : Totals) (rows : List Row)
    (size : n.valid → rows.length = n.kind.toNat) :
    ∃ out, call n s rows = some out ∧ BatchPost n s rows out ∧
      (roomLoop step n s rows).returns .entry out :=
  Deferred.batch entry fast slow start guarded checked n s rows size

theorem bytes {m : Bytes.Memory} {x : Bytes.Call} {v : Bytes.Slice}
    (view : Bytes.View m x v) (s : Totals) (initial : Bytes.Opening m x s)
    (snap : Nat → Bytes.Memory) (writes : ∀ j, j < v.count.toNat → Bytes.Writes m (snap j) x) :
    ∃ out, Bytes.run entry fast slow m x s snap = some out ∧
      call (Bytes.lengths v.count) s v.selected = some out ∧
      BatchPost (Bytes.lengths v.count) s v.selected out ∧
      (roomLoop step (Bytes.lengths v.count) s v.selected).returns .entry out := by
  rw [Bytes.agreement entry fast slow start guarded checked view s initial snap writes,
      ← agreement _ _ _ (fun _ => Bytes.size view)]
  obtain ⟨out, actual, post⟩ := batch _ s _ (fun _ => Bytes.size view)
  exact ⟨out, actual, actual, post⟩

open DeltaStream (shape Report observe)

def drive (s : Totals) (k : Nat) : List (List Row) → Option Report
  | [] => some ⟨s, k, 0⟩
  | rows :: rest =>
    match call (shape rows.length) s rows with
    | none => none
    | some out =>
      let next := k + out.accepted.toNat
      if out.code = 0 then drive out.totals next rest
      else some ⟨out.totals, next, out.code⟩

private theorem sized {n : Nat} (small : n ≤ 65535) :
    (shape n).valid → n = (shape n).kind.toNat := by
  intro _
  change n = (BitVec.ofNat 64 n).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem chunks (s : Totals) (k : Nat) (parts : List (List Row))
    (small : ∀ xs ∈ parts, xs.length ≤ 65535) :
    drive s k parts = some (observe s k parts.flatten) := by
  rw [← DeltaStream.chunks _ _ _ small]
  induction parts generalizing s k with
  | nil => rfl
  | cons xs rest ih =>
    rw [drive, agreement _ _ _ (sized (small xs (by simp))), DeltaStream.drive]
    have tail : ∀ ys ∈ rest, ys.length ≤ 65535 := fun ys hy => small ys (by simp [hy])
    cases DeltaTotal.run (shape xs.length) s xs with
    | none => rfl
    | some out => simp only [ih _ _ tail]

theorem regroup (s : Totals) (left right : List (List Row))
    (a : ∀ xs ∈ left, xs.length ≤ 65535) (b : ∀ xs ∈ right, xs.length ≤ 65535)
    (same : left.flatten = right.flatten) :
    drive s 0 left = drive s 0 right := by
  rw [chunks _ _ left a, chunks _ _ right b, same]

theorem retry {xs : List Row} {s : Totals} {out : Outcome Totals} (small : xs.length ≤ 65535)
    (actual : call (shape xs.length) s xs = some out) (bad : out.code ≠ 0) :
    let rest := xs.drop out.accepted.toNat
    call (shape rest.length) out.totals rest = some ⟨out.totals, 0, out.code⟩ := by
  rw [agreement _ _ _ (sized small)] at actual
  dsimp only
  have few : (xs.drop out.accepted.toNat).length ≤ 65535 := by rw [List.length_drop]; omega
  rw [agreement _ _ _ (sized few)]
  exact DeltaStream.retry small actual bad

#print axioms start
#print axioms guarded
#print axioms checked
#print axioms agreement
#print axioms batch
#print axioms bytes
#print axioms chunks
#print axioms regroup
#print axioms retry
end NiuePay.A64.Deferred.Linked
