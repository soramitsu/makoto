import MutationCore
import AppendCore
import SelectedCore

/-!
Drive the projected table operations with the actual hash and search
loops. Only the selected bucket is borrowed. The helper returns the
new chain and, on growth, a capacity and an allocation request.
-/
namespace NativeProof.MutationExecution
open GetAllocation (Bytes)
open SearchRead SearchExecution TableUpdates HistoryTable
open MutationCore (Trace)

def install (t : TableState) (i : Fin 4) (xs : Chain) (cap : Nat) : TableState :=
  ⟨putChain t.buckets i xs, fun j => if j = i then cap else t.capacity j⟩

-- The selected position and its bounds come from the actual search.
-- This lets different implementations discharge the two mutating calls.
structure Selection where
  replace : Chain → Nat → Bytes → Option (Chain × Bytes)
  erase : Chain → Nat → Option (Chain × (Bytes × Bytes))

def core : Selection := ⟨SelectedCore.replace, SelectedCore.erase⟩

structure Refines (impl : Selection) : Prop where
  replace : ∀ xs i v, xs.length ≤ WideReserve.slots 48 → i < xs.length →
    impl.replace xs i v = SelectedCore.replace xs i v
  erase : ∀ xs i, xs.length ≤ WideReserve.slots 48 → i < xs.length →
    impl.erase xs i = SelectedCore.erase xs i

theorem core_refines : Refines core := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

def resolve (impl : Selection) (t : TableState) (deny : Bool) : Trace → Option TableRun
  | .fault => none
  | .done reply => some ⟨t, reply, []⟩
  | .hash k next => do
    let i ← hash k
    resolve impl t deny (next i)
  | .find slot k next => do
    if h : slot < 4 then
      let i ← locate (t.buckets ⟨slot, h⟩) k
      resolve impl t deny (next i)
    else failure
  | .replace slot i v next => do
    if h : slot < 4 then
      let j : Fin 4 := ⟨slot, h⟩
      let (xs, old) ← impl.replace (t.buckets j) i v
      resolve impl (install t j xs (t.capacity j)) deny (next old)
    else failure
  | .erase slot i next => do
    if h : slot < 4 then
      let j : Fin 4 := ⟨slot, h⟩
      let (xs, e) ← impl.erase (t.buckets j) i
      resolve impl (install t j xs (t.capacity j)) deny (next e)
    else failure
  | .append slot e next => do
    if h : slot < 4 then
      let j : Fin 4 := ⟨slot, h⟩
      let r ← AppendCore.run (t.buckets j) (t.capacity j) e deny
      let out ← resolve impl (install t j r.chain r.cap) deny (next r.ok)
      return { out with calls := r.calls ++ out.calls }
    else failure

-- The imperative code performs one lookup. The specification uses a
-- separate lookup for the reservation decision. They must select the same
-- position even when several keys collide.
private theorem unchanged (b : Buckets) (i : Fin 4) : putChain b i (b i) = b := by
  funext j
  by_cases eq : j = i <;> simp [putChain, eq]

private theorem noop (t : TableState) (k : Bytes) :
    setCap t k (t.capacity (bucket k)) t.buckets = t := by
  have same : (fun j => if j = bucket k then t.capacity (bucket k) else t.capacity j) = t.capacity := by
    funext j
    by_cases eq : j = bucket k <;> simp [eq]
  simp [setCap, same]

theorem matches_update (impl : Selection) (support : Refines impl)
    (t : TableState) (k : Bytes) (v : Option Bytes) (deny : Bool)
    (fits : Searchable t.buckets k)
    (room : (t.buckets (bucket k)).length ≤ t.capacity (bucket k))
    (budget : t.capacity (bucket k) ≤ WideReserve.slots 48) :
    resolve impl t deny (MutationCore.expected k v) = update t k v deny := by
  have lookup := lookup_result t.buckets k fits.bytes fits.key fits.depth fits.keys
  have hashed := hash_result k fits.bytes fits.key
  have located := locate_result _ k fits.depth fits.keys
  simp only [MutationCore.expected, update, lookup, write, resolve, hashed, Option.bind_eq_bind,
    Option.bind_some, if_pos (bucket k).isLt, dif_pos (bucket k).isLt, Fin.eta, located]
  cases pos : find (t.buckets (bucket k)) k with
  | some i =>
    obtain ⟨bound, _, old, _⟩ := found _ _ _ pos
    have len := Nat.le_trans room budget
    cases v <;>
      simp only [resolve, dif_pos (bucket k).isLt, Fin.eta, support.erase _ _ len bound,
        support.replace _ _ _ len bound, SelectedCore.replace_eq,
        SelectedCore.erase_eq, List.getElem?_eq_getElem bound, Option.map_some, Option.bind_eq_bind,
        Option.bind_some, old, needsSlot, patch, space, install, setCap] <;> rfl
  | none =>
    have absent : first (t.buckets (bucket k)) k = none := by
      simpa [first] using (miss _ _).mp pos
    rw [absent]
    cases v with
    | none =>
      simp [resolve, patch, needsSlot, space, unchanged, noop]
    | some data =>
      simp only [resolve, dif_pos (bucket k).isLt, Fin.eta, AppendCore.agrees _ _ _ _ room budget,
        Option.bind_eq_bind, Option.bind_some, needsSlot, patch, Option.isNone_none,
        Option.isSome_some, Bool.and_self]
      generalize space (t.buckets (bucket k)).length (t.capacity (bucket k)) true deny = p
      cases ok : p.ok <;> simp [resolve, install, unchanged, setCap]

def invoke (impl : Selection) (t : TableState) (k : Bytes) (v : Option Bytes) (deny : Bool) :=
  resolve impl t deny (MutationCore.start k v)

theorem implements (impl : Selection) (support : Refines impl)
    (t : TableState) (k : Bytes) (v : Option Bytes) (deny : Bool)
    (sound : Sound t) (key : keyOK k) : invoke impl t k v deny = update t k v deny := by
  rw [invoke, MutationCore.control]
  exact matches_update impl support _ _ _ _ (searchable sound key) (sound.room _) (sound.budget _)

def run := invoke core

theorem agrees (t : TableState) (k : Bytes) (v : Option Bytes) (deny : Bool)
    (sound : Sound t) (key : keyOK k) : run t k v deny = update t k v deny :=
  implements core core_refines t k v deny sound key

-- Predict the complete result from the original table. In particular a
-- replacement changes the value in place, removal closes the gap without
-- permuting the tail, and only a missing insertion may increase capacity.
def prediction (t : TableState) (k : Bytes) (v : Option Bytes) (deny : Bool) : TableRun :=
  let i := bucket k
  let old := contents t k
  let p := space (t.buckets i).length (t.capacity i) (needsSlot old v) deny
  if p.ok then ⟨setCap t k p.cap (updated t.buckets k v), .ok old, p.calls⟩
  else ⟨t, .error (), p.calls⟩

theorem exact_result (t : TableState) (k : Bytes) (v : Option Bytes) (deny : Bool)
    (sound : Sound t) (key : keyOK k) :
    run t k v deny = some (prediction t k v deny) := by
  have fits := searchable sound key
  let need := needsSlot (contents t k) v
  let p := space (t.buckets (bucket k)).length (t.capacity (bucket k)) need deny
  have failed : p.ok = false → p.cap = t.capacity (bucket k) ∧ need = true :=
    (space_sound _ _ need deny (sound.room (bucket k)) (sound.budget _)).2.2.1
  simp only [agrees _ _ _ _ sound key, update, read_view _ _ sound.placed fits, Option.bind_eq_bind,
    Option.bind_some, write_result _ _ _ _ sound.placed fits]
  change (do
    let (b, reply) ← some (if need && !p.ok then (t.buckets, Except.error ())
      else (updated t.buckets k v, Except.ok (contents t k)))
    pure (TableRun.mk (setCap t k p.cap b) reply p.calls)) =
    some (if p.ok then ⟨setCap t k p.cap (updated t.buckets k v), .ok (contents t k), p.calls⟩
      else ⟨t, .error (), p.calls⟩)
  cases ok : p.ok with
  | true => simp
  | false => simp [(failed ok).1, (failed ok).2, noop]

theorem isolated (t : TableState) (k : Bytes) (v : Option Bytes) (deny : Bool)
    (sound : Sound t) (key : keyOK k) (r : TableRun) (ran : run t k v deny = some r)
    (i : Fin 4) (other : i ≠ bucket k) :
    r.state.buckets i = t.buckets i ∧ r.state.capacity i = t.capacity i := by
  rw [exact_result _ _ _ _ sound key] at ran
  cases Option.some.inj ran
  dsimp only [prediction]
  split <;> simp [setCap, updated, putChain, other]

-- Check every dispatch even when called with an ill-formed trace.
-- No slot index is reduced modulo four.
theorem bad_bucket (impl : Selection) (t : TableState) (deny : Bool) (n i : Nat) (past : 4 ≤ n) (k v : Bytes) :
    resolve impl t deny (.find n k (fun _ => .done (.ok none))) = none ∧
    resolve impl t deny (.replace n i v (fun _ => .done (.ok none))) = none ∧
    resolve impl t deny (.erase n i (fun _ => .done (.ok none))) = none ∧
    resolve impl t deny (.append n (k, v) (fun _ => .done (.ok none))) = none := by
  simp [resolve, Nat.not_lt.mpr past]
  rfl

run_cmd do
  checkNativeProofAxioms ``core_refines
  checkNativeProofAxioms ``matches_update
  checkNativeProofAxioms ``implements
  checkNativeProofAxioms ``agrees
  checkNativeProofAxioms ``exact_result
  checkNativeProofAxioms ``isolated
  checkNativeProofAxioms ``bad_bucket

end NativeProof.MutationExecution
