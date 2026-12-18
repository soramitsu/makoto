import LocalWireShape

/-!
The shared stream includes a lookup marker for each lookup record.
Every successful event emits a fixed row shape. This follows from the
constructor at the site, independently of the actual operand values.
-/
namespace NativeProof.LocalWireShape
open LocalWire (Row Rows)
open LocalWireTransfer (Pending walk shared)
open LocalTimeline (Mark Line)
open LocalPorts (Samples Data)

private theorem nextShape {n : Nat} {h : HeaderTrace.Capture} {s : Pending} {m : Mark}
    {p : Row × Pending} (ok : LocalWireTransfer.next n h s m = some p) :
    Fits .shared p.1 := by
  unfold LocalWireTransfer.next at ok
  dsimp only at ok
  split at ok <;> simp [Option.bind_eq_some_iff] at ok
  all_goals
    first
    | subst p
    | obtain ⟨_, _, rfl⟩ := ok
    | obtain ⟨_, _, _, _, rfl⟩ := ok
    rfl

private theorem walkShape {n : Nat} {h : HeaderTrace.Capture} {s : Pending}
    {ms : Line} {rs : Rows} (ok : walk n h s ms = some rs) : Shaped .shared rs := by
  induction ms generalizing s rs with
  | nil =>
    rw [walk] at ok
    split at ok
    · cases ok
      simp [Shaped]
    · contradiction
  | cons m ms ih =>
    rw [walk] at ok
    obtain ⟨⟨r, rest⟩, first, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, later, ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact nextShape first
    · exact ih later x mem

private theorem streamShape {n : Nat} {ms : LocalTimeline.Rows} {ps : LocalPhase.Rows}
    {hs : List HeaderTrace.Capture} {xs : List Samples} {ts : List Data}
    {fs : List (List ReleaseSite.Sample)} {rs : Rows}
    (ok : shared n ms ps hs xs ts fs = some rs) : Shaped .shared rs := by
  induction n, ms, ps, hs, xs, ts, fs using LocalWireTransfer.shared.induct generalizing rs with
  | case1 n last fs =>
    rw [shared] at ok
    exact walkShape ok
  | case2 n ms rest ps more h hs xs ls ops ts fs frees ih =>
    rw [shared] at ok
    obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨call, first, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨later, tail, ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨⟨_, _, _⟩, _, rfl⟩ := List.mem_map.mp mem
        rfl
      · exact walkShape first r mem
    · exact ih tail r mem
  | case3 => simp [shared] at ok

theorem sharedShape {hs : List HeaderTrace.Capture} {xs : List Samples} {ts : List Data}
    {fs : List (List ReleaseSite.Sample)} {rs : Rows}
    (ok : LocalWireTransfer.transfer hs xs ts fs = some rs) : Shaped .shared rs :=
  streamShape ok

run_cmd do
  checkNativeProofAxioms ``sharedShape

end NativeProof.LocalWireShape
