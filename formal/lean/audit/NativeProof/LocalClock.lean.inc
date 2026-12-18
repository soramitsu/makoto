import LocalSwap

/-!
Recover allocation clock changes directly from the interleaving.
The incoming argument grants precede B. Only growth can grant
inside the log, and the release hook runs before consuming a free.
-/
namespace NativeProof.LocalClock
open LocalTimeline (Mark Line schedule direct move writeAt freeAt)
open LocalSwap (samples)

-- True for a grant, false for a free. The next operation distinguishes
-- a grant from a refusal or reservation with spare capacity.
def pulse (m : Mark) (next : Option Mark) : List Bool :=
  match m.2 with
  | .outer tag _ => if tag = 'F'.toNat then [false] else []
  | .sample 7 =>
    match next with
    | some (_,.outer tag 0) =>
      if tag = 'T'.toNat ∨ tag = 'W'.toNat then [true] else []
    | _ => []
  | _ => []

def actions : Line → List Bool
  | [] => []
  | m :: ms => pulse m ms.head? ++ actions ms

def valid (start : Nat) : Line → Bool
  | [] => true
  | m :: ms => start == m.1 && valid (start + (pulse m ms.head?).length) ms

-- Include the first marker after the prefix as lookahead. Its own
-- action never contributes to its timestamp.
def elapsed (next : Mark) : Line → List Bool
  | [] => []
  | m :: ms => pulse m (ms.head?.or (some next)) ++ elapsed next ms

theorem atMarker {start : Nat} {front rest : Line} {m : Mark}
    (ok : valid start (front ++ m :: rest) = true) :
    m.1 = start + (elapsed m front).length ∧
    actions (front ++ m :: rest) = elapsed m front ++ actions (m :: rest) := by
  induction front generalizing start with
  | nil =>
    rw [List.nil_append, valid, Bool.and_eq_true] at ok
    exact ⟨(beq_iff_eq.mp ok.1).symm, rfl⟩
  | cons x xs ih =>
    rw [List.cons_append, valid, Bool.and_eq_true] at ok
    obtain ⟨tick, events⟩ := ih ok.2
    have head : (xs ++ m :: rest).head? = xs.head?.or (some m) := by cases xs <;> rfl
    rw [head] at tick
    rw [List.cons_append, actions, events, head, elapsed, List.length_append,
        List.append_assoc, ← Nat.add_assoc]
    exact ⟨tick, rfl⟩

def grant : ArenaTrace.Action → Bool
  | .grant .. => true
  | .free .. => false

def starts := LocalPlan.plan.map LocalPlan.Row.start ++ [0]

def observed (t : Nat) (row : Line) := List.replicate t true ++ actions row

theorem clock :
    starts.length = schedule.length ∧
    (starts.zip schedule).all (fun (n,row) => valid n row) = true ∧
    List.zipWith observed starts schedule = ReleaseSite.intended.map (List.map grant) := by
  decide +kernel

theorem counts :
    starts.sum = 43 ∧
    (schedule.flatMap actions).count true = 7 ∧
    (schedule.flatMap actions).count false = 50 := by decide +kernel

-- The tick of each marker names the precise prefix of the allocator
-- ledger, including multiple observations between allocations.
theorem prefixAt {i t : Nat} {front rest : Line} {m : Mark}
    (ini : starts[i]? = some t) (row : schedule[i]? = some (front ++ m :: rest)) :
    ∃ es, ReleaseSite.intended[i]? = some es ∧
      m.1 = t + (elapsed m front).length ∧
      (es.take m.1).map grant = List.replicate t true ++ elapsed m front ∧
      (es.drop m.1).map grant = actions (m :: rest) := by
  have atRow : (starts.zip schedule)[i]? = some (t,front ++ m :: rest) :=
    List.getElem?_zip_eq_some.mpr ⟨ini,row⟩
  have mem := List.mem_of_getElem? atRow
  have ok : valid t (front ++ m :: rest) = true := List.all_eq_true.mp clock.2.1 _ mem
  obtain ⟨atTick, parts⟩ := atMarker ok
  have indexed := congrArg (fun ys => ys[i]?) clock.2.2.symm
  simp only [List.getElem?_zipWith, ini, row, List.getElem?_map, Option.map_eq_some_iff] at indexed
  obtain ⟨es,ledger,eq⟩ := indexed
  change es.map grant = List.replicate t true ++ actions (front ++ m :: rest) at eq
  rw [parts, ← List.append_assoc] at eq
  have len : m.1 = (List.replicate t true ++ elapsed m front).length := by
    simp [atTick]
  refine ⟨es,ledger,atTick,?_,?_⟩
  · rw [List.map_take, eq, len, List.take_left]
  · rw [List.map_drop, eq, len, List.drop_left]

def positions (ms : Line) :=
  (samples 0 0 ms).map fun (_, ordinal, m) => (m, ordinal)

def expected (r : LocalPlan.Row) :=
  (LocalRoute.program r).map fun p => ((p.tick, LocalTimeline.Event.sample p.site), p.ordinal)

theorem descriptors : direct.map positions = LocalPlan.plan.map expected := by decide +kernel

theorem controls :
    let drop := freeAt 2 0
    let ready := writeAt 3 0
    valid 1 [(1,.sample 7), move 2 0, drop, ready] = true ∧
    valid 1 [(1,.sample 7), move 1 0, drop, ready] = false ∧
    valid 1 [(1,.sample 7), writeAt 2 1] = false ∧
    valid 2 [drop, writeAt 2 0] = false := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``atMarker
  checkNativeProofAxioms ``clock
  checkNativeProofAxioms ``counts
  checkNativeProofAxioms ``prefixAt
  checkNativeProofAxioms ``descriptors
  checkNativeProofAxioms ``controls

end NativeProof.LocalClock
