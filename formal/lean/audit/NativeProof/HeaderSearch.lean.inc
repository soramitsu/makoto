import HeaderExecution
import TransferOrigin

/-!
At each search, the selected header and every stored-key cell are read
from the joint state left by the preceding call. Argument grants change
the live allocation inventory but leave these initialized bytes intact.
-/
namespace NativeProof.HeaderSearch
open TransferBytes (Memory Holds bytes)
open HeaderExecution (start run Rows)
open TransferRange (Sample)
open ArenaTrace (Groups)
open HeaderTrace (Capture)
open PlainTrace (Frame)
open PlainPlan (Row Use rows)
open PlainOrigin (cell raw source)

variable {table n k j p : Nat} {calls : Groups} {stop es : List Arena.Event}
  {fs : List Frame} {f : Frame} {ts : List (List Sample)} {cs : List Capture}
  {c : Capture} {m last : Memory} {states : List Memory} {data : List Sample}
  {r : Row} {u : Use} {fields : List (List ArenaFields.Sample)}

theorem before (replay : Rows table m calls ts cs)
    (ran : run m calls ts (cs.map Capture.items) = some (last, states))
    (atCall : calls[n]? = some es) (atTransfers : ts[n]? = some data)
    (atTable : cs[n]? = some c) :
    ∃ h, (m :: states)[n]? = some h ∧ HeaderWords.Represents h table c.before := by
  induction n generalizing m calls ts cs states with
  | zero =>
    cases calls with
    | nil => contradiction
    | cons events calls =>
      cases ts with
      | nil => contradiction
      | cons steps ts =>
        cases cs with
        | nil => contradiction
        | cons x cs =>
          cases Option.some.inj atTable
          rw [Rows] at replay
          exact ⟨m, rfl, replay.1.1⟩
  | succ n ih =>
    cases calls with
    | nil => contradiction
    | cons events calls =>
      cases ts with
      | nil => contradiction
      | cons steps ts =>
        cases cs with
        | nil => contradiction
        | cons x cs =>
          rw [Rows] at replay
          simp only [List.map_cons, run, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq] at ran
          obtain ⟨⟨final, images⟩, tail, eq⟩ := ran
          cases eq
          exact ih replay.2 tail atCall atTransfers atTable

theorem grants (m : Memory) {args : List (Nat × Nat)}
    (paid : es.map PlainTrace.charge = args.map some) :
    es.foldl TransferPhysical.release m = m := by
  induction es generalizing args with
  | nil => rfl
  | cons event es ih =>
    cases args with
    | nil => contradiction
    | cons a args =>
      simp only [List.map_cons, List.cons.injEq] at paid
      cases event with
      | free => cases paid.1
      | grant => exact ih paid.2

def Selected (table : Nat) (calls : Groups) (fs : List Frame) (states : List Memory) : Prop :=
  ∀ (n : Nat) (r : Row), rows[n]? = some r →
    ∃ f m es, fs[n]? = some f ∧ (start table :: states)[n]? = some m ∧ calls[n]? = some es ∧
      (es.take r.purchases.length).foldl TransferPhysical.release m = m ∧
      HeaderWords.read m (table + 24*r.slot) = some ⟨f.selected.ptr, r.len, r.cap⟩

theorem selected (checked : HeaderTrace.Verified table calls fs ts cs)
    (replay : Rows table (start table) calls ts cs)
    (ran : run (start table) calls ts (cs.map Capture.items) = some (last, states))
    (searches : PlainTrace.check Arena.empty rows calls fs = true) : Selected table calls fs states := by
  intro n r pos
  have length : rows.length = HeaderPlan.plan.length := by decide +kernel
  have lt := (List.getElem?_eq_some_iff.mp pos).1
  rw [length] at lt
  obtain ⟨_, es, f, data, c, _, call, frame, transfer, active, matchRow, _⟩ :=
    checked n _ (List.getElem?_eq_getElem lt)
  obtain ⟨h, here, inline⟩ := before replay ran call transfer active
  obtain ⟨es', f', _, call', frame', paid, _, _, search⟩ :=
    PlainTrace.reached Arena.initial searches pos
  cases Option.some.inj (call.symm.trans call')
  cases Option.some.inj (frame.symm.trans frame')
  obtain ⟨_, base, _, _, _, addr, hit, len, cap, _⟩ := matchRow
  obtain ⟨_, location, count, size, _⟩ := search.2.2.2.1
  refine ⟨f, h, es, frame, here, call, grants _ paid, ?_⟩
  have seen := HeaderWords.readback inline hit
  rw [← addr, location, base, ← len, ← cap, count, size] at seen
  exact seen

private theorem position {s : Arena.State} {a : PlainTrace.Sample}
    (stored : source u = some (j,p)) (checked : PlainTrace.test s r f u a = true) :
    PlainTrace.AtEntry r f j (cell a) := by
  cases u with
  | probe i q =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj stored)
    cases a with
    | read => contradiction
    | probe => exact (of_decide_eq_true checked).2.2.2.2.1
  | read pos q offset v =>
    cases pos with
    | none => contradiction
    | some i =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj stored)
      cases a with
      | probe => contradiction
      | read =>
        simp only [PlainTrace.test, Bool.and_eq_true, decide_eq_true_eq] at checked
        exact checked.1

def Stored (table : Nat) (calls : Groups) (fs : List Frame) (ts : List (List Sample))
    (states : List Memory) : Prop :=
  ∀ (n k j p : Nat) (r : Row) (u : Use), rows[n]? = some r → r.uses[k]? = some u →
    source u = some (j,p) →
    ∃ f m a, fs[n]? = some f ∧ (start table :: states)[n]? = some m ∧ f.data[k]? = some a ∧
      HeaderWords.read m (table + 24*r.slot) = some ⟨f.selected.ptr, r.len, r.cap⟩ ∧
      PlainTrace.AtEntry r f j (cell a) ∧ Holds m (cell a).addr [(raw (cell a)).2] ∧
      ∀ b : Nat, b < 24 →
        ∃ x ops op v, TransferOrigin.locate calls ts n (f.selected.ptr + j*48 + b) = some x ∧
          x.call < n ∧ ts[x.call]? = some ops ∧ ops[x.op]? = some op ∧
          TransferImage.localSource op = true ∧ (bytes op.input)[x.offset]? = some v ∧
          m (f.selected.ptr + j*48 + b) = some v

def Verified (table : Nat) (calls : Groups) (fs : List Frame) (ts : List (List Sample))
    (cs : List Capture) : Prop :=
  ∃ last states, run (start table) calls ts (cs.map Capture.items) = some (last, states) ∧
    Selected table calls fs states ∧ Stored table calls fs ts states

theorem verify (joined : HeaderExecution.Verified table calls stop fs ts cs fields)
    (searches : PlainTrace.check Arena.empty rows calls fs = true)
    (origins : PlainOrigin.Continuous fields fs)
    (inputs : TransferOrigin.Verified calls ts fs) : Verified table calls fs ts cs := by
  obtain ⟨last, states, _, ran, _, _, _, _, samples⟩ := joined.execution
  have headers := selected joined.stores joined.rows ran searches
  refine ⟨last, states, ran, headers, ?_⟩
  intro n k j p r u pos use stored
  obtain ⟨i, vs, f, a, rfl, index, frame, atUse, mem⟩ := origins n k j p r u pos use stored
  obtain ⟨m, state, fieldsAt⟩ := samples i vs index
  obtain ⟨other, before, _, frame', state', _, _, header⟩ := headers (i+1) r pos
  cases Option.some.inj (frame.symm.trans frame')
  cases Option.some.inj (state.symm.trans state')
  obtain ⟨_, f', _, _, seen, _, _, _, valid⟩ := PlainTrace.reached Arena.initial searches pos
  cases Option.some.inj (frame.symm.trans seen)
  obtain ⟨sample, which, tested⟩ := PlainTrace.paired valid use
  cases Option.some.inj (atUse.symm.trans which)
  have place := position stored tested
  have field := fieldsAt _ mem
  refine ⟨f, m, a, frame, state, atUse, header, place, field, ?_⟩
  obtain ⟨f', a', same, data, read⟩ := inputs (i+1) k j p r u pos use stored
  cases Option.some.inj (frame.symm.trans same)
  cases Option.some.inj (atUse.symm.trans data)
  intro b lt
  obtain ⟨x, ops, op, v, whereFrom, earlier, group, atOp, localIn, byte, sameByte⟩ := read b lt
  rw [← place.2]
  exact ⟨x, ops, op, v, whereFrom, earlier, group, atOp, localIn, byte,
    (field b (by simpa [TransferBytes.size] using lt)).trans sameByte⟩

run_cmd do
  checkNativeProofAxioms ``before
  checkNativeProofAxioms ``grants
  checkNativeProofAxioms ``selected
  checkNativeProofAxioms ``verify

end NativeProof.HeaderSearch
