import SelectedCalls
import DispatchC
import SearchC
import AppendC
import GrowC

/-!
Interpret the calls of the pinned C insert and remove bodies. Local
drops are checked by DispatchC.transfer, then hidden from the caller.
Argument indices and the allocator result come from the reached path.
-/
namespace NativeProof.TableC
open GetAllocation (Bytes)
open HistoryTable SearchRead
open MutationExecution (install)
open MutationCore (Trace)

def resolve (t : TableState) (deny : Bool) : Trace → Option TableRun
  | .fault => none
  | .done reply => some ⟨t, reply, []⟩
  | .hash k next => do
    let i ← SearchC.hash k
    resolve t deny (next i)
  | .find slot k next => do
    if h : slot < 4 then
      let i ← SearchC.locate (t.buckets ⟨slot, h⟩) k
      resolve t deny (next i)
    else failure
  | .replace slot i v next => do
    if h : slot < 4 then
      let j : Fin 4 := ⟨slot, h⟩
      let (xs, old) ← ReplaceC.start (t.buckets j) i v
      resolve (install t j xs (t.capacity j)) deny (next old)
    else failure
  | .erase slot i next => do
    if h : slot < 4 then
      let j : Fin 4 := ⟨slot, h⟩
      let (xs, e) ← EraseMove.start (t.buckets j) i
      resolve (install t j xs (t.capacity j)) deny (next e)
    else failure
  | .append slot e next => do
    if h : slot < 4 then
      let j : Fin 4 := ⟨slot, h⟩
      let r ← AppendC.run GrowC.grow (t.buckets j) (t.capacity j) e deny
      let out ← resolve (install t j r.chain r.cap) deny (next r.ok)
      return { out with calls := r.calls ++ out.calls }
    else failure

def invoke (t : TableState) (k : Bytes) (v : Option Bytes) (deny : Bool) :=
  resolve t deny (DispatchC.start k v)

-- The C remainder and the Core bounds check agree because the executed
-- hash loop returns a valid bucket. Search in that bucket is total.
theorem selected (t : TableState) (k : Bytes) (v : Option Bytes) (deny : Bool)
    (sound : Sound t) (valid : keyOK k) :
    invoke t k v deny = MutationExecution.invoke SelectedCalls.selection t k v deny := by
  have fit := searchable sound valid
  have slot := (bucket k).isLt
  have search := SearchC.located _ k fit.depth (sound.keys _) valid
  have pos := SearchExecution.locate_result _ k fit.depth fit.keys
  rw [invoke, DispatchC.control, MutationExecution.invoke, MutationCore.control, DispatchC.bridge]
  simp only [resolve, MutationExecution.resolve, SearchC.hashed k valid,
    SearchExecution.hash_result k valid.1 valid.2, Option.bind_eq_bind, Option.bind_some,
    Nat.mod_eq_of_lt slot, DispatchC.afterHash, if_pos slot, dif_pos slot, Fin.eta, search, pos]
  cases find (t.buckets (bucket k)) k with
  | some i =>
    cases v <;> simp only [resolve, MutationExecution.resolve, dif_pos slot, Fin.eta,
      SelectedCalls.selection]
  | none =>
    cases v with
    | none => rfl
    | some data =>
      simp only [resolve, MutationExecution.resolve, dif_pos slot, Fin.eta,
        AppendC.agrees GrowC.grow GrowC.agrees _ _ _ _ (sound.room _) (sound.budget _)]
      generalize AppendCore.run _ _ _ deny = result
      cases result with
      | none => rfl
      | some r => cases ok : r.ok <;> simp [resolve, MutationExecution.resolve, ok]

theorem agrees (t : TableState) (k : Bytes) (v : Option Bytes) (deny : Bool)
    (sound : Sound t) (valid : keyOK k) : invoke t k v deny = update t k v deny :=
  (selected t k v deny sound valid).trans
    (MutationExecution.implements _ SelectedCalls.refines _ _ _ _ sound valid)

theorem exact_result (t : TableState) (k : Bytes) (v : Option Bytes) (deny : Bool)
    (sound : Sound t) (valid : keyOK k) :
    invoke t k v deny = some (MutationExecution.prediction t k v deny) := by
  rw [agrees _ _ _ _ sound valid, ← MutationExecution.agrees _ _ _ _ sound valid]
  exact MutationExecution.exact_result _ _ _ _ sound valid

-- Continue from the returned state even after a refused insertion.
def run (t : TableState) : List TableReplay.Input → Option (List TableReplay.Report)
  | [] => some []
  | x :: xs => do
    let r ← invoke t x.key x.value (decide (x.failAt = 1))
    let rest ← run r.state xs
    return TableReplay.capture r :: rest

theorem histories (t : TableState) (xs : List TableReplay.Input)
    (sound : Sound t) (keys : ∀ x ∈ xs, keyOK x.key) :
    run t xs = TableReplay.replay t xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    have valid := keys x (List.mem_cons_self ..)
    obtain ⟨r, ran, ok⟩ := update_sound t x.key x.value (decide (x.failAt = 1)) sound valid
    have preserved : Sound r.state := by
      unfold Outcome at ok
      cases rep : r.reply with
      | ok old =>
        rw [rep] at ok
        exact ok.1
      | error =>
        rw [rep] at ok
        change r.state = t at ok
        rw [ok]
        exact sound
    have tail := ih r.state preserved (fun y hy => keys y (List.mem_cons_of_mem _ hy))
    unfold TableReplay.replay at tail ⊢
    simp only [run, TableReplay.execute, TableReplay.step, agrees _ _ _ _ sound valid,
      MutationExecution.implements _ MutationExecution.core_refines _ _ _ _ sound valid, ran,
      Option.bind_eq_bind, Option.bind_some, tail]

run_cmd do
  checkNativeProofAxioms ``selected
  checkNativeProofAxioms ``agrees
  checkNativeProofAxioms ``exact_result
  checkNativeProofAxioms ``histories

end NativeProof.TableC
