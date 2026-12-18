import TransferPhysical
import PlainOrigin

/-!
Find the earlier local assignment behind each byte of a stored-key
observation. Track positions in the transfer stream, never byte equality
or payload identities. A shift reads the old map even on overlap. A
release breaks every link in the affected range before any reuse.
-/
namespace NativeProof.TransferOrigin
open Arena (Event)
open ArenaTrace (Groups)
open TransferRange (Sample)
open TransferImage (localSource localResult)
open TransferBytes (Memory bytes)
open TransferPhysical (release change batch blank run)
open PlainOrigin (source raw cell)

structure Input where
  call : Nat
  op : Nat
  offset : Nat
  deriving DecidableEq, Repr

abbrev Map := Nat → Option Input
abbrev Stream := List (List Sample)

def read (ts : Stream) (x : Input) : Option UInt8 := do
  let row ← ts[x.call]?
  let a ← row[x.op]?
  if localSource a then (bytes a.input)[x.offset]? else none

def project (ts : Stream) (m : Map) : Memory :=
  fun p => (m p).bind (read ts)

def retire (m : Map) : Event → Map
  | .grant _ => m
  | .free b => fun p => if b.base ≤ p ∧ p < b.base+b.size then none else m p

def assign (m : Map) (i j : Nat) (a : Sample) : Map :=
  if localResult a then m
  else if localSource a then
    fun p => if a.dst ≤ p ∧ p < a.dst+a.input.length*24 then
      some ⟨i,j,p-a.dst⟩ else m p
  else fun p => if a.dst ≤ p ∧ p < a.dst+a.width then m (a.src+(p-a.dst)) else m p

def group (m : Map) (i j clock : Nat) (es : List Event) : List Sample → Map
  | [] => es.foldl retire m
  | a :: tail =>
    let old := (es.take (a.tick-clock)).foldl retire m
    group (assign old i j a) i (j+1) a.tick (es.drop (a.tick-clock)) tail

def past (m : Map) (i : Nat) : Groups → Stream → Map
  | es :: calls, row :: ts => past (group m i 0 0 es row) (i+1) calls ts
  | _, _ => m

def locate (calls : Groups) (ts : Stream) (n : Nat) : Map :=
  past (fun _ => none) 0 (calls.take n) (ts.take n)

variable {m : Map} {ts all : Stream} {i j k : Nat} {row data : List Sample}
  {a : Sample} {calls : Groups} {images : List Memory} {last image : Memory}

theorem events (m : Map) (es : List Event) :
    project ts (es.foldl retire m) = es.foldl release (project ts m) := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    have one : project ts (retire m e) = release (project ts m) e := by
      cases e with
      | grant => rfl
      | free b =>
        funext p
        simp only [project, retire, release, TransferExpand.clear]
        split <;> rfl
    rw [one]

theorem assigned (atRow : ts[i]? = some row) (atOp : row[j]? = some a) :
    project ts (assign m i j a) = change (project ts m) a := by
  unfold assign change
  split
  · rfl
  split
  · rename_i localIn
    funext p
    simp only [project, TransferBytes.write, TransferBytes.place, TransferBytes.size]
    split
    · simp [read, atRow, atOp, localIn]
    · rfl
  · funext p
    simp only [project, TransferBytes.move]
    split <;> rfl

private theorem position {α : Type} {xs ys : List α} {x : α} (eq : xs.drop i = x :: ys) :
    xs[i]? = some x ∧ xs.drop (i+1) = ys := by
  have here := congrArg (fun l => l[0]?) eq
  have tail := congrArg (List.drop 1) eq
  exact ⟨by simpa using here, by simpa using tail⟩

theorem rowBytes (atRow : ts[i]? = some row) (rest : row.drop j = data)
    (clock : Nat) (es : List Event) :
    project ts (group m i j clock es data) = batch (project ts m) clock es data := by
  induction data generalizing j m clock es with
  | nil => exact events m es
  | cons a data ih =>
    obtain ⟨here, later⟩ := position rest
    rw [group, batch]
    simp only [ih later, assigned atRow here, events]

theorem earlier (ran : run (project all m) calls ts = some (last, images))
    (seen : images[k]? = some image) (segment : all.drop i = ts.take (k+1)) :
    project all (past m i (calls.take (k+1)) (ts.take (k+1))) = image := by
  induction calls generalizing i m ts k images with
  | nil => cases ts <;> simp_all [run]
  | cons es calls ih =>
    cases ts with
    | nil => contradiction
    | cons row ts =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at ran
      obtain ⟨⟨final, history⟩, tail, eq⟩ := ran
      cases eq
      rw [List.take_succ_cons] at segment
      obtain ⟨here, later⟩ := position segment
      have one := rowBytes (m := m) here (j := 0) (data := row) rfl 0 es
      rw [List.take_succ_cons, List.take_succ_cons, past]
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at seen
        exact one.trans seen
      | succ k =>
        rw [← one] at tail
        exact ih tail seen later

theorem lookup (ran : run blank calls ts = some (last, images))
    (seen : images[k]? = some image) :
    project (ts.take (k+1)) (locate calls ts (k+1)) = image :=
  earlier (m := fun _ => none) ran seen rfl

theorem origin {n p : Nat} {b : UInt8}
    (got : project (ts.take n) m p = some b) :
    ∃ x row a, m p = some x ∧ x.call < n ∧ ts[x.call]? = some row ∧ row[x.op]? = some a ∧
      localSource a = true ∧ (bytes a.input)[x.offset]? = some b := by
  unfold project at got
  rw [Option.bind_eq_some_iff] at got
  obtain ⟨x, found, seen⟩ := got
  simp only [read, Option.bind_eq_bind, Option.bind_eq_some_iff] at seen
  obtain ⟨row, atRow, a, atOp, index⟩ := seen
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atRow
  rw [List.length_take] at lt
  have before : x.call < n := by omega
  rw [List.getElem?_take_of_lt before] at atRow
  split at index
  · exact ⟨x, row, a, found, before, atRow, atOp, by assumption, index⟩
  · contradiction

def Verified (calls : Groups) (ts : Stream) (frames : List PlainTrace.Frame) : Prop :=
  ∀ (n k j p : Nat) (r : PlainPlan.Row) (u : PlainPlan.Use),
    PlainPlan.rows[n]? = some r → r.uses[k]? = some u → source u = some (j,p) →
    ∃ f sample, frames[n]? = some f ∧ f.data[k]? = some sample ∧
      ∀ b : Nat, b < 24 →
        ∃ x row a v, locate calls ts n ((cell sample).addr+b) = some x ∧ x.call < n ∧
          ts[x.call]? = some row ∧ row[x.op]? = some a ∧ localSource a = true ∧
          (bytes a.input)[x.offset]? = some v ∧ (bytes [(raw (cell sample)).2])[b]? = some v

theorem verify {fields : List (List ArenaFields.Sample)} {frames : List PlainTrace.Frame}
    {stop : List Event} (physical : TransferPhysical.Verified calls stop ts fields)
    (origins : PlainOrigin.Continuous fields frames) : Verified calls ts frames := by
  obtain ⟨_, last, images, ran, _, _, allFields⟩ := physical
  intro n k j p r u active used stored
  obtain ⟨i, values, f, sample, rfl, atRow, atFrame, atUse, mem⟩ := origins n k j p r u active used stored
  obtain ⟨image, found, cells⟩ := allFields i values atRow
  have held := cells _ mem
  rw [← lookup ran found] at held
  refine ⟨f, sample, atFrame, atUse, ?_⟩
  intro b lt
  have inside : b < (bytes [(raw (cell sample)).2]).length := by
    simpa [TransferBytes.size] using lt
  have got := held b inside
  rw [List.getElem?_eq_getElem inside] at got
  obtain ⟨x, row, a, eq, before, groupAt, opAt, localIn, byte⟩ := origin got
  exact ⟨x, row, a, _, eq, before, groupAt, opAt, localIn, byte, List.getElem?_eq_getElem inside⟩

-- Three identical entries. Looking at any of their bytes in isolation
-- cannot determine which call supplied it. The two ranges overlap.
private def appendAt (p : Nat) : Sample := ⟨1,0,256,p,48,[0,0],[0,0]⟩
private def shift : Sample := ⟨4,0,1072,1024,96,[0,0,0,0],[0,0,0,0]⟩
private def fixture : Stream :=
  [[appendAt 1024], [appendAt 1072], [appendAt 1120], [shift], [], [appendAt 1024]]
private def eventsAt : Groups :=
  [[], [], [], [], [.free ⟨1,1024,144⟩, .grant ⟨2,1024,144⟩], []]

theorem controls :
    locate eventsAt fixture 3 1024 = some ⟨0,0,0⟩ ∧
    locate eventsAt fixture 4 1024 = some ⟨1,0,0⟩ ∧
    locate eventsAt fixture 4 1072 = some ⟨2,0,0⟩ ∧
    locate eventsAt fixture 4 1119 = some ⟨2,0,47⟩ ∧
    locate eventsAt fixture 5 1024 = none ∧
    locate eventsAt fixture 5 1120 = none ∧
    locate eventsAt fixture 6 1024 = some ⟨5,0,0⟩ ∧
    locate eventsAt fixture 6 1072 = none := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``events
  checkNativeProofAxioms ``assigned
  checkNativeProofAxioms ``rowBytes
  checkNativeProofAxioms ``earlier
  checkNativeProofAxioms ``lookup
  checkNativeProofAxioms ``origin
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``controls

end NativeProof.TransferOrigin
