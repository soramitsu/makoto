import LocalKeyRoute
import HeaderSearch

/-!
Every stored-key probe or load reads one complete earlier caller key.
The proof follows writes and releases through the same addresses as
the byte interpreter. It never identifies an origin by matching bytes.
-/
namespace NativeProof.LocalKeys
open LocalKeyRoute (Valid Uniform legal events shift)
open TransferOrigin (Stream Map locate past group retire)
open TransferRange (Sample)
open TransferPlan (Op plan)
open TransferImage (Heap)
open TransferSequence (Batch Series)
open TransferBytes (bytes Memory Holds)
open Arena (State Event run Good empty)
open ArenaTrace (Groups)
open PlainTrace (Frame Cell)
open PlainPlan (Row Use rows)
open PlainOrigin (raw source cell)
open HeaderExecution (start)

variable {all ts : Stream} {s t : State} {m : Map} {calls : Groups}
  {table i j n k clock : Nat} {es stop : List Event} {h last : Heap}
  {row data : List Sample} {ops : List Op} {schedule : List (List Op)}
  {history : List Heap} {f : Frame} {fs : List Frame} {r : Row}
  {cs : List HeaderTrace.Capture} {fields : List (List ArenaFields.Sample)}

private theorem position {α : Type} {xs ys : List α} {x : α} (eq : xs.drop i = x :: ys) :
    xs[i]? = some x ∧ xs.drop (i+1) = ys := by
  have here := congrArg (fun l => l[0]?) eq
  have tail := congrArg (List.drop 1) eq
  exact ⟨by simpa using here, by simpa using tail⟩

theorem batch (ok : Good s) (valid : Valid all s m) (layout : ops.all legal = true)
    (atRow : all[i]? = some row) (rest : row.drop k = data)
    (done : Batch s h clock es ops data t last) :
    Valid all t (group m i k clock es data) := by
  induction ops generalizing data m s h clock es k with
  | nil =>
    cases data with
    | cons => contradiction
    | nil => exact events ok valid done.1
  | cons op ops ih =>
    cases data with
    | nil => contradiction
    | cons a data =>
      obtain ⟨mid, next, _, runTo, good, _, checked, _, _, tail⟩ := done
      obtain ⟨here, later⟩ := position rest
      rw [List.all_cons, Bool.and_eq_true] at layout
      have before := events ok valid runTo
      have after := LocalKeyRoute.written good before layout.1 checked atRow here
      rw [group]
      exact ih good after layout.2 later tail

theorem leading (ok : Good s) (valid : Valid all s m)
    (layout : schedule.flatten.all legal = true) (offset : all.drop i = ts)
    (ordered : Series s h calls schedule ts history) (n : Nat) :
    ∃ t, run s (calls.take n).flatten = some t ∧
      Valid all t (past m i (calls.take n) (ts.take n)) := by
  induction calls generalizing s m h schedule ts history n i with
  | nil => rw [List.take_nil]; exact ⟨s, rfl, valid⟩
  | cons es calls ih =>
    cases n with
    | zero => exact ⟨s, rfl, valid⟩
    | succ n =>
      cases schedule with
      | nil => contradiction
      | cons ops schedule =>
        cases ts with
        | nil => contradiction
        | cons data ts =>
          cases history with
          | nil => contradiction
          | cons y history =>
            obtain ⟨mid, ran, good, _, done, tail⟩ := ordered
            obtain ⟨here, later⟩ := position offset
            rw [List.flatten_cons, List.all_append, Bool.and_eq_true] at layout
            have next := batch (k := 0) ok valid layout.1 here rfl done
            obtain ⟨u, finish, after⟩ := ih good next layout.2 later tail n
            refine ⟨u, ?_, after⟩
            rw [List.take_succ_cons, List.flatten_cons, Arena.append, ran, Option.bind_some, finish]

theorem purchases {args : List (Nat × Nat)} (only : es.map PlainTrace.charge = args.map some)
    (m : Map) : es.foldl retire m = m := by
  induction es generalizing args with
  | nil => rfl
  | cons e es ih =>
    cases args with
    | nil => contradiction
    | cons a args =>
      simp only [List.map_cons, List.cons.injEq] at only
      cases e with
      | free => cases only.1
      | grant => exact ih only.2

-- The newest argument grants cannot change the origins of the
-- history at the instant the hash table is searched.
theorem search (ordered : Series empty [] calls plan ts history)
    (searches : PlainTrace.check empty rows calls fs = true)
    (active : rows[n]? = some r) (frame : fs[n]? = some f) (entry : j < r.len) (v : Bool) :
    Uniform ts (locate calls ts n) (f.selected.ptr + j*48 + shift v) v := by
  obtain ⟨s, before, valid⟩ :=
    leading (i := 0) Arena.initial (LocalKeyRoute.initial ts) LocalKeyRoute.geometry rfl ordered n
  obtain ⟨es, a, mid, _, here, paid, ran, _, checked⟩ :=
    PlainTrace.reached Arena.initial searches active
  cases Option.some.inj (frame.symm.trans here)
  rw [Arena.append, before, Option.bind_some] at ran
  have atSearch := events (Arena.safe Arena.initial before) valid ran
  rw [purchases paid] at atSearch
  obtain ⟨_, _, _, _, room, allocation⟩ := checked.2.2.2.1
  split at allocation
  · omega
  obtain ⟨b, live, _, base, size⟩ := allocation
  rw [← base]
  exact atSearch.fields b live j (by omega) v

-- One raw pair per direct call. The construction proof checks the
-- temporary objects from argument capture to the actual append operand.
def Appends (ts : Stream) (args : List (Nat × Nat)) : Prop :=
  ∀ (i j : Nat) (ops : List Sample) (op : Sample),
    ts[i]? = some ops → ops[j]? = some op → op.kind = 1 →
      ∃ k v, args[i]? = some (k,v) ∧ op.input = [k,v]

variable {args : List (Nat × Nat)} {addr : Nat} {mem : Memory}

def FromCaller (calls : Groups) (ts : Stream) (args : List (Nat × Nat))
    (n addr : Nat) (mem : Memory) : Prop :=
  ∃ i j ops a key value, i < n ∧ args[i]? = some (key,value) ∧
    ts[i]? = some ops ∧ ops[j]? = some a ∧ a.kind = 1 ∧ a.input = [key,value] ∧
    Holds mem addr [key] ∧
    ∀ b : Nat, b < 24 → locate calls ts n (addr+b) = some ⟨i,j,b⟩

theorem caller (ap : Appends ts args) (same : Uniform ts (locate calls ts n) addr false)
    (read : ∀ b : Nat, b < 24 →
      ∃ x row op v, locate calls ts n (addr+b) = some x ∧ x.call < n ∧
        ts[x.call]? = some row ∧ row[x.op]? = some op ∧
        TransferImage.localSource op = true ∧ (bytes op.input)[x.offset]? = some v ∧
        mem (addr+b) = some v) :
    FromCaller calls ts args n addr mem := by
  obtain ⟨x, _, _, _, whereFrom, earlier, _⟩ := read 0 (by decide)
  simp only [Nat.add_zero] at whereFrom
  have occupied : locate calls ts n addr ≠ none := by rw [whereFrom]; simp
  obtain ⟨i, j, ops, a, atCall, atOp, tag, allBytes⟩ := same occupied
  have tag := tag.resolve_right (fun bad => by cases bad.1)
  simp only [tag, ↓reduceIte, shift, Bool.false_eq_true, Nat.add_zero] at allBytes
  cases Option.some.inj (whereFrom.symm.trans (allBytes 0 (by decide)))
  obtain ⟨key, value, atArgs, fields⟩ := ap i j ops a atCall atOp tag
  refine ⟨i, j, ops, a, key, value, earlier, atArgs, atCall, atOp, tag, fields, ?_, allBytes⟩
  intro b inside
  have lt : b < 24 := by simpa [TransferBytes.size] using inside
  obtain ⟨y, data, op, v, loc, _, groupAt, opAt, _, byte, actual⟩ := read b lt
  cases Option.some.inj (loc.symm.trans (allBytes b lt))
  cases Option.some.inj (groupAt.symm.trans atCall)
  cases Option.some.inj (opAt.symm.trans atOp)
  rw [fields, show bytes [key,value] = bytes [key] ++ bytes [value] by
    rw [← List.singleton_append]
    exact List.flatMap_append, List.getElem?_append_left inside] at byte
  exact actual.trans byte.symm

def Stored (table : Nat) (calls : Groups) (fs : List Frame) (ts : Stream)
    (args : List (Nat × Nat)) (states : List Memory) : Prop :=
  ∀ (n k j p : Nat) (r : Row) (u : Use),
    rows[n]? = some r → r.uses[k]? = some u → source u = some (j,p) →
    ∃ f mem a, fs[n]? = some f ∧ (start table :: states)[n]? = some mem ∧
      f.data[k]? = some a ∧ PlainTrace.AtEntry r f j (cell a) ∧
      HeaderWords.read mem (table + 24*r.slot) = some ⟨f.selected.ptr, r.len, r.cap⟩ ∧
      Holds mem (cell a).addr [(raw (cell a)).2] ∧
      FromCaller calls ts args n (cell a).addr mem

def Verified (table : Nat) (calls : Groups) (fs : List Frame)
    (ts : Stream) (cs : List HeaderTrace.Capture) (args : List (Nat × Nat)) : Prop :=
  ∃ last states, HeaderExecution.run (start table) calls ts (cs.map HeaderTrace.Capture.items) =
    some (last,states) ∧ Stored table calls fs ts args states

theorem verify (headers : HeaderSearch.Verified table calls fs ts cs) (ap : Appends ts args)
    (searches : PlainTrace.check empty rows calls fs = true)
    (ranges : TransferTrace.check calls ts = true)
    (images : TransferImage.Verified calls stop ts fields) :
    Verified table calls fs ts cs args := by
  obtain ⟨last, states, ran, _, cells⟩ := headers
  obtain ⟨_, history, done, _⟩ := images
  have fits : TransferFits.Fits empty [] := by simp [TransferFits.Fits]
  have ordered := TransferSequence.series Arena.initial fits ranges TransferSequence.grid done
  refine ⟨last, states, ran, ?_⟩
  intro n k j p r u active used stored
  obtain ⟨f, mem, a, frame, before, sample, header, place, held, read⟩ :=
    cells n k j p r u active used stored
  have same := search ordered searches active frame place.1 false
  refine ⟨f, mem, a, frame, before, sample, place, header, held, ?_⟩
  rw [place.2]
  exact caller ap same read

run_cmd do
  checkNativeProofAxioms ``batch
  checkNativeProofAxioms ``leading
  checkNativeProofAxioms ``purchases
  checkNativeProofAxioms ``search
  checkNativeProofAxioms ``caller
  checkNativeProofAxioms ``verify

end NativeProof.LocalKeys
