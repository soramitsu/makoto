import LocalKeys

/-!
A replacement saves one value, an erase saves an entire entry. Both
read the old value before any transfer in that call. Recover the first
transfer's exact source bytes from the preceding calls alone.
-/
namespace NativeProof.LocalSaved
open Arena (Event State empty Good)
open ArenaTrace (Groups)
open TransferOrigin (Stream project locate)
open TransferPlan (Op plan)
open TransferRange (Sample Safe)
open TransferTrace (Reached)
open TransferSequence (Series)
open TransferPhysical (reads sources run blank)
open TransferBytes (Memory Holds)
open PlainPlan (Row rows)
open LocalKeyRoute (Uniform)

def slot (kind : Nat) := if kind = 3 then 1 else 0
def offset (kind : Nat) := if kind = 3 then 24 else 0

abbrev Save (kind : Nat) := kind = 3 ∨ kind = 5

abbrev Shape (r : Row) (a : Op) :=
  a.src ≠ 0 ∧ a.tick = r.purchases.length ∧
    a.srcOff + offset a.kind = a.srcOff/48*48 + 24 ∧
    a.owners.length = slot a.kind + 1

def legal (n : Nat) :=
  match rows[n]?, plan[n]? with
  | some r, some ops =>
    ops.zipIdx.all fun (a,k) => decide (Save a.kind → k = 0 ∧ Shape r a)
  | _, _ => false

theorem inventory :
    (List.range plan.length).all legal = true ∧
    (plan.flatten.filter fun a => decide (Save a.kind)).length = 16 := by decide +kernel

variable {calls : Groups} {ts : Stream} {fs : List PlainTrace.Frame}
  {ops : List Op} {op : Op} {data : List Sample} {a : Sample}
  {n k j value : Nat} {es stop : List Event} {s : State}
  {m last : Memory} {images : List Memory} {history : List TransferImage.Heap}
  {fields : List (List ArenaFields.Sample)}

theorem first (row : plan[n]? = some ops) (pos : ops[k]? = some op)
    (old : Save op.kind) : k = 0 ∧ ∃ r, rows[n]? = some r ∧ Shape r op := by
  have ok := List.all_eq_true.mp inventory.1 n (List.mem_range.mpr (List.getElem?_eq_some_iff.mp row).1)
  cases h : rows[n]? with
  | none => simp [legal, h] at ok
  | some r =>
    simp only [legal, h, row] at ok
    have seen : (op,k) ∈ ops.zipIdx := List.mem_zipIdx_iff_getElem?.mpr pos
    have spec := (of_decide_eq_true (List.all_eq_true.mp ok _ seen)) old
    exact ⟨spec.1, r, rfl, spec.2⟩

-- Go from a captured position to the plan. This direction accounts
-- for every observed save, including an empty returned descriptor.
theorem operation (ranges : TransferTrace.check calls ts = true)
    (atCall : ts[n]? = some data) (atOp : data[k]? = some a) :
    ∃ ops op es s, plan[n]? = some ops ∧ ops[k]? = some op ∧
      calls[n]? = some es ∧ Reached calls n es op a s := by
  have length := congrArg (fun xs => xs[n]?) (TransferTrace.counts (schedule := plan) ranges).symm
  simp only [List.getElem?_map, atCall, Option.map_some, Option.map_eq_some_iff] at length
  obtain ⟨ops, row, size⟩ := length
  have lt : k < ops.length := by rw [size]; exact (List.getElem?_eq_some_iff.mp atOp).1
  have pos := List.getElem?_eq_getElem lt
  obtain ⟨es, data', a', s, callAt, traceAt, opAt, seen⟩ := TransferTrace.reached ranges row pos
  cases Option.some.inj (atCall.symm.trans traceAt)
  cases Option.some.inj (atOp.symm.trans opAt)
  exact ⟨ops, _, es, s, row, pos, callAt, seen⟩

theorem bound (ranges : TransferTrace.check calls ts = true)
    (atCall : ts[n]? = some data) (atOp : data[k]? = some a)
    (field : a.input[j]? = some value) : value < 2^192 := by
  obtain ⟨_, op, _, _, _, _, _, seen⟩ := operation ranges atCall atOp
  have lt : j < op.owners.length := by
    rw [seen.safe.checked.2.2.2.2.2.2.2.1]
    exact (List.getElem?_eq_some_iff.mp field).1
  obtain ⟨_, here, _, small, _⟩ := seen.safe.referents j _ (List.getElem?_eq_getElem lt)
  cases Option.some.inj (field.symm.trans here)
  exact small

private theorem prefixReads (valid : sources m calls ts)
    (ran : run m calls ts = some (last,images))
    (atRow : calls[n]? = some es) (atCall : ts[n]? = some data) :
    ∃ prior, (m :: images)[n]? = some prior ∧ reads prior 0 es data := by
  induction calls generalizing m ts n images with
  | nil => simp at atRow
  | cons e calls ih =>
    cases ts with
    | nil => contradiction
    | cons d ts =>
      cases n with
      | zero =>
        cases Option.some.inj atRow
        cases Option.some.inj atCall
        exact ⟨m, rfl, valid.1⟩
      | succ n =>
        simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at ran
        obtain ⟨⟨final, tail⟩, rest, eq⟩ := ran
        cases eq
        exact ih (m := TransferPhysical.batch m 0 e d) (n := n) valid.2 rest atRow atCall

def prior (calls : Groups) (ts : Stream) (n : Nat) :=
  project (ts.take n) (locate calls ts n)

theorem observed (physical : TransferPhysical.Verified calls stop ts fields)
    (atRow : calls[n]? = some es) (atCall : ts[n]? = some data) :
    reads (prior calls ts n) 0 es data := by
  obtain ⟨valid, _, _, ran, _⟩ := physical
  obtain ⟨m, seen, read⟩ := prefixReads valid ran atRow atCall
  cases n with
  | zero =>
    cases Option.some.inj seen
    exact read
  | succ n =>
    unfold prior
    rw [TransferOrigin.lookup ran seen]
    exact read

theorem component (held : Holds m a.src a.input) (old : Save a.kind)
    (length : a.input.length = slot a.kind + 1)
    (field : a.input[slot a.kind]? = some value) : Holds m (a.src + offset a.kind) [value] := by
  rcases old with tag | tag
  · simp only [slot, offset, tag, ↓reduceIte] at length field ⊢
    obtain ⟨key, eq⟩ : ∃ key, a.input = [key,value] := by
      cases data : a.input with
      | nil => simp [data] at length
      | cons x xs =>
        cases xs with
        | nil => simp [data] at length
        | cons y ys =>
          simp [data] at length field
          exact ⟨_, by rw [length, field]⟩
    rw [eq] at held
    exact ((TransferBytesChain.pair _ _ key value).mp held).2
  · simp [slot, offset, tag] at length field ⊢
    have eq : a.input = [value] := by
      cases data : a.input with
      | nil => simp [data] at length
      | cons x xs =>
        simp [data] at length field
        rw [length, field]
    rwa [eq] at held

theorem saved (ordered : Series empty [] calls plan ts history)
    (searches : PlainTrace.check empty rows calls fs = true)
    (ranges : TransferTrace.check calls ts = true)
    (physical : TransferPhysical.Verified calls stop ts fields)
    (atCall : ts[n]? = some data) (atOp : data[k]? = some a) (old : Save a.kind) :
    k = 0 ∧ a.output = a.input ∧
    ∃ value, a.output[slot a.kind]? = some value ∧
      Holds (prior calls ts n) (a.src + offset a.kind) [value] ∧
      Uniform ts (locate calls ts n) (a.src + offset a.kind) true := by
  obtain ⟨ops, op, es, s, row, pos, callAt, seen⟩ := operation ranges atCall atOp
  have kind := seen.safe.checked.1
  obtain ⟨rfl, r, rAt, src, tick, start, len⟩ :=
    first row pos (show Save op.kind by rw [← kind]; exact old)
  have length : a.input.length = slot a.kind + 1 :=
    seen.safe.checked.2.2.2.2.2.2.2.1.symm.trans (kind.symm ▸ len)
  have width := seen.safe.checked.2.2.1
  have eq := seen.safe.checked.2.2.2.1
  have lt : slot a.kind < a.input.length := by omega
  have field := List.getElem?_eq_getElem lt
  obtain ⟨es', _, _, paidAt, _, paid, _⟩ := PlainTrace.reached Arena.initial searches rAt
  cases Option.some.inj (callAt.symm.trans paidAt)
  refine ⟨rfl, eq, _, by rw [eq]; exact field, ?_, ?_⟩
  · have read := observed physical callAt atCall
    cases data with
    | nil => contradiction
    | cons x xs =>
      cases Option.some.inj atOp
      have notLocal : TransferImage.localSource a = false := by
        rcases old with h | h <;> simp [TransferImage.localSource, h]
      have held := read.1 notLocal
      rw [Nat.sub_zero, seen.safe.checked.2.1, tick, HeaderSearch.grants _ paid] at held
      exact component held old length field
  · obtain ⟨t, before, valid⟩ :=
      LocalKeys.leading (i := 0) Arena.initial (LocalKeyRoute.initial ts) LocalKeyRoute.geometry rfl ordered n
    have ran := seen.ran
    rw [TransferTrace.historyTo, Arena.append, before, Option.bind_some] at ran
    have prefixOK := LocalKeyRoute.events (Arena.safe Arena.initial before) valid ran
    rw [seen.safe.checked.2.1, tick, LocalKeys.purchases paid] at prefixOK
    have fromLive := seen.safe.fromLive
    rw [TransferRange.Owned, if_neg src] at fromLive
    obtain ⟨b, live, _, base, fits, _⟩ := fromLive
    have room : op.srcOff / 48 * 48 + 48 ≤ b.size := by
      rw [kind] at length
      unfold offset at start
      unfold slot at length
      split at start <;> rename_i flag <;> simp [flag] at length <;> omega
    rw [kind, base, Nat.add_assoc, start, ← Nat.add_assoc]
    exact prefixOK.fields b live _ room true

run_cmd do
  checkNativeProofAxioms ``inventory
  checkNativeProofAxioms ``first
  checkNativeProofAxioms ``operation
  checkNativeProofAxioms ``bound
  checkNativeProofAxioms ``observed
  checkNativeProofAxioms ``component
  checkNativeProofAxioms ``saved

end NativeProof.LocalSaved
