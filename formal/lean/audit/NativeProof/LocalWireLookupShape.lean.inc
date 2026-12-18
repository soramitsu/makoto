import LocalWireShape

/-!
The caller writes each lookup in phases. Its successful result fixes the
field kinds independently of the addresses, the number of hash steps and
the number of comparisons. A K record has one further decimal field
per stored key byte. An empty key adds no fields.
-/
namespace NativeProof.LocalWireShape
open LocalWire (Row Rows)
open LocalWireTransfer (record)
open LocalWireLookup (vector operands candidate call walk lookup)
open PlainTrace (Frame)
open LocalPorts (Samples)
open LocalCaller (Observation)

private theorem sourceOf {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = some ys) {y : β} (mem : y ∈ ys) : ∃ x, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    cases ok
    contradiction
  | cons x xs ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
    obtain ⟨z, hz, rest, hr, rfl⟩ := ok
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨x, hz⟩
    · exact ih hr later

private theorem operandShape (n t : Nat) {f : Frame} {p : LocalOperands.Pair}
    {e : LocalPredicateOrder.Item} {args : Row} (ok : operands f p e = some args) :
    Fits .lookup (record (LocalPhase.tag e) n t args) := by
  match e with
  | .ordinary .key =>
    rw [operands] at ok
    cases ok
    change Fits .lookup (record 75 n t _)
    simp [Fits, record, vector, infer, LocalWire.field, LocalWire.kind, Function.comp_def]
  | .ordinary .compare =>
    obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp ok
    rfl
  | .test _ =>
    rw [operands] at ok
    cases ok
    rfl
  | .ordinary .query | .ordinary .hash | .ordinary .bucket | .ordinary .exit => contradiction

private theorem candidateShape {n t : Nat} {f : Frame} {p : LocalOperands.Pair} {rs : Rows}
    (ok : candidate n t f p = some rs) : Shaped .lookup rs := by
  intro r hr
  unfold candidate at ok
  obtain ⟨e, step⟩ := sourceOf ok hr
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at step
  obtain ⟨args, read, rfl⟩ := step
  exact operandShape n t read

private theorem callShape {n t : Nat} {o : Observation} {f : Frame} {xs : Samples} {rs : Rows}
    (ok : call n t o f xs = some rs) : Shaped .lookup rs := by
  simp only [call, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨key, _, _, _, probes, seen, rfl⟩ := ok
  intro r hr
  simp only [List.mem_append, List.mem_singleton] at hr
  rcases hr with (((rfl | hash) | rfl) | tested) | rfl
  · rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hash
    rfl
  · rfl
  · obtain ⟨rows, mem, within⟩ := List.mem_flatten.mp tested
    obtain ⟨p, accepted⟩ := sourceOf seen mem
    exact candidateShape accepted _ within
  · rfl

private theorem walkShape {n : Nat} {os : List Observation} {ps : List LocalPlan.Row}
    {fs : List Frame} {ss : List Samples} {rs : Rows} (ok : walk n os ps fs ss = some rs) :
    Shaped .lookup rs := by
  induction n, os, ps, fs, ss using LocalWireLookup.walk.induct generalizing rs with
  | case1 =>
    rw [walk] at ok
    cases ok
    simp [Shaped]
  | case2 _ _ _ _ _ _ _ _ _ ih =>
    simp only [walk, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
    obtain ⟨first, called, later, next, rfl⟩ := ok
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · exact callShape called _ h
    · exact ih next _ h
  | case3 =>
    rw [walk] at ok
    · contradiction
    · assumption
    · assumption

theorem lookupShape {frames : List Frame} {xs : List Samples} {rs : Rows}
    (ok : lookup frames xs = some rs) : Shaped .lookup rs :=
  walkShape ok

run_cmd do
  checkNativeProofAxioms ``lookupShape

end NativeProof.LocalWireShape
