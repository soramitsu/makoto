import ProjectionResult

/-!
The fallible prefix of projection.rs. A permit describes a successful
nonzero try_reserve_exact on an empty vector. A zero request succeeds
without acquiring storage. Track column identities, requested payload
bytes and ordinary returns, including rejection by the linked batch.
Allocator overhead, extra capacity, actual addresses, unwinding and
the Rust implementation of drop are outside this model.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Boundary
open NiuePay.Batch ColumnMemory
open DeltaStream (Report)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
attribute [local irreducible] record batches

def requested (width len : Nat) :=
  if 0 < width ∧ width ≤ 65535 then min width len else 0

def columns := stores.map Prod.fst

theorem layout :
    columns = List.range 8 ∧ stores.map Prod.snd = columns.map ColumnMemory.wide ∧
    columns.map (fun c => stride (wide c)) = [1,8,8,8,8,8,8,1] := by decide

/-- The first denied request stops acquisition before any later column. -/
def owned (width len : Nat) (permit : Nat → Bool) : List Nat :=
  if requested width len = 0 then [] else columns.takeWhile permit

/-- Struct drop visits all fields in order. Only a field with an
allocation returns storage. -/
def releases (held : List Nat) := (List.range 8).filter (fun c => c ∈ held)

/-- An unmatched or repeated return fails. Success reports what is left. -/
def discharge : List Nat → List Nat → Option (List Nat)
  | live, [] => some live
  | live, c :: cs =>
    if c ∈ live then discharge (live.erase c) cs else none

def scratch (n : Nat) : Vectors := fun c =>
  ⟨0, if c < 8 then n else 0, fun _ => none⟩

inductive Exit where
  | failed (opening : Totals) (column : Nat)
  | returned (report : Report)

structure Trace where
  attempts : List Nat
  acquired : List Nat
  invoked : Bool
  outcome : Option Exit
  released : List Nat

/-- The attempt list includes the failing column. Invocation enters the
producer and batch loop. None retains the underlying model's stuck case. -/
def run (width : Nat) (b : Bases) (s : Totals) (rs : List Receipt) (m : Memory)
    (permit : Nat → Bool) : Trace :=
  let held := owned width rs.length permit
  let finish := fun attempts invoked outcome =>
    Trace.mk attempts held invoked outcome (releases held)
  if 0 < width ∧ width ≤ 65535 then
    if rs.length = 0 then finish columns false (some (.returned ⟨s,0,0⟩))
    else if held.length < 8 then
      finish (columns.take (held.length+1)) false (some (.failed s held.length))
    else finish columns true
      ((record width b s rs (scratch (min width rs.length)) m).map Exit.returned)
  else finish [] false (some (.returned ⟨s,0,7⟩))

variable {width len k : Nat} {permit : Nat → Bool} {rs : List Receipt}

private theorem acquired (width len : Nat) (permit : Nat → Bool) :
    ∃ k, k ≤ 8 ∧ owned width len permit = List.range k := by
  unfold owned
  split
  · exact ⟨0, by decide, rfl⟩
  · rw [layout.1, List.takeWhile_eq_take_findIdx_not, List.take_range]
    exact ⟨_, Nat.min_le_right _ _, rfl⟩

private theorem dropOrder : ∀ i : Fin 9, releases (List.range i.val) = List.range i.val :=
  by decide

private theorem drain (ids : List Nat) : discharge ids ids = some [] := by
  induction ids with
  | nil => rfl
  | cons c cs ih => simp [discharge, ih]

/-- All exits return exactly the owned fields, with no duplicate returns. -/
theorem cleanup (width : Nat) (b : Bases) (s : Totals) (rs : List Receipt) (m : Memory)
    (permit : Nat → Bool) :
    let t := run width b s rs m permit
    t.acquired.length ≤ 8 ∧ t.released = t.acquired ∧ t.released.Nodup ∧
    discharge t.acquired t.released = some [] := by
  obtain ⟨i, bound, ids⟩ := acquired width rs.length permit
  have order := dropOrder ⟨i, Nat.lt_succ_of_le bound⟩
  have exactDrop : releases (List.range i) = List.range i := order
  unfold run
  dsimp only
  repeat' split
  all_goals simp only [ids, exactDrop, List.length_range, bound, List.nodup_range,
    drain, and_self]

def payload (n : Nat) (ids : List Nat) :=
  (ids.map fun c => stride (wide c)).sum * n

private theorem monotone {a b : List Nat} (sub : a.Sublist b) (n : Nat) :
    payload n a ≤ payload n b := by
  unfold payload
  apply Nat.mul_le_mul_right
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons x _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons x _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add_left ih _

theorem full (n : Nat) : payload n columns = 50 * n := by
  rw [payload, layout.2.2]
  rfl

/-- Any intermediate set during acquisition or release fits within the
payload at the end of acquisition, including a failed prefix. -/
theorem peak (width len : Nat) (permit : Nat → Bool) {live : List Nat}
    (during : live.Sublist (owned width len permit)) :
    let n := requested width len
    payload n live ≤ payload n (owned width len permit) ∧
    payload n (owned width len permit) ≤ 50 * n ∧ 50 * n ≤ 3276750 := by
  have held : (owned width len permit).Sublist columns := by
    unfold owned
    split
    · exact List.nil_sublist _
    · exact List.takeWhile_sublist _
  refine ⟨monotone during _, ?_, ?_⟩
  · rw [← full]
    exact monotone held _
  · unfold requested
    split <;> omega

theorem invalid (bad : ¬ (0 < width ∧ width ≤ 65535)) (b : Bases) (s : Totals)
    (rs : List Receipt) (m : Memory) (permit : Nat → Bool) :
    run width b s rs m permit =
      ⟨[],[],false,some (.returned ⟨s,0,7⟩),[]⟩ := by
  simp [run, owned, requested, bad, releases]

theorem emptyInput (valid : 0 < width ∧ width ≤ 65535) (b : Bases) (s : Totals)
    (m : Memory) (permit : Nat → Bool) :
    run width b s [] m permit =
      ⟨columns,[],false,some (.returned ⟨s,0,0⟩),[]⟩ := by
  simp [run, owned, requested, valid, releases]

private theorem nonzero (valid : 0 < width ∧ width ≤ 65535) (pos : 0 < len) :
    requested width len ≠ 0 := by
  rw [requested, if_pos valid]
  omega

/-- For every possible first denial, the caller tries exactly through k,
does not enter the loop, keeps the opening totals and releases fields 0..k-1.
No assumption concerns permits beyond the first denial. -/
theorem failed (valid : 0 < width ∧ width ≤ 65535) (pos : 0 < rs.length)
    (index : k < 8) (earlier : ∀ c, c < k → permit c = true) (stop : permit k = false)
    (b : Bases) (s : Totals) (m : Memory) :
    run width b s rs m permit =
      ⟨List.range (k+1), List.range k, false, some (.failed s k), List.range k⟩ := by
  have found : (List.range 8).findIdx (fun c => !permit c) = k := by
    apply (List.findIdx_eq (by simpa using index)).mpr
    constructor
    · simp [stop]
    · intro j hj
      simp [earlier j hj]
  have held : owned width rs.length permit = List.range k := by
    rw [owned, if_neg (nonzero valid pos), layout.1, List.takeWhile_eq_take_findIdx_not,
      found, List.take_range, Nat.min_eq_left (Nat.le_of_lt index)]
  have order : releases (List.range k) = List.range k :=
    dropOrder ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt index)⟩
  simp only [run, held, if_pos valid, if_neg (Nat.ne_of_gt pos), List.length_range,
    if_pos index, layout.1, List.take_range, Nat.min_eq_left index, order]

/-- The exact requested capacity suffices, including a short final batch. -/
theorem ready (width : Nat) (rs : List Receipt) :
    roomFor width rs (scratch (min width rs.length)) := by
  intro c hc
  simp [scratch, hc]

/-- The underlying address, alignment and separation contract is still
required. No assumption about acceptance by the kernel is needed. -/
theorem success (valid : 0 < width ∧ width ≤ 65535) (pos : 0 < rs.length)
    (granted : ∀ c, c < 8 → permit c = true) {b : Bases}
    (space : Allocated (scratch (min width rs.length)) b) (size : rs.length < 2^64)
    (s : Totals) (m : Memory) :
    ∃ o, run width b s rs m permit =
        ⟨columns,columns,true,some (.returned o),columns⟩ ∧
      Summary s (rs.map project) o ∧
      batches width s (rs.map project) = some (o,List.range (readEnd width rs.length o)) := by
  have all : (List.range 8).findIdx (fun c => !permit c) = (List.range 8).length := by
    apply List.findIdx_eq_length.mpr
    intro c hc
    simp [granted c (List.mem_range.mp hc)]
  have held : owned width rs.length permit = columns := by
    rw [owned, if_neg (nonzero valid pos), layout.1, List.takeWhile_eq_take_findIdx_not,
      all, List.take_length]
  have count : columns.length = 8 := by rw [layout.1, List.length_range]
  have order : releases columns = columns := by rw [layout.1]; exact dropOrder ⟨8, by decide⟩
  obtain ⟨o, ran, spec, reads, _⟩ := result valid.1 valid.2 space (ready width rs) size s m
  refine ⟨o, ?_, spec, reads⟩
  simp [run, held, valid, Nat.ne_of_gt pos, count, order, ran]

#print axioms layout
#print axioms cleanup
#print axioms full
#print axioms peak
#print axioms invalid
#print axioms emptyInput
#print axioms failed
#print axioms ready
#print axioms success
end NiuePay.A64.Deferred.Capture.Projection.Boundary
