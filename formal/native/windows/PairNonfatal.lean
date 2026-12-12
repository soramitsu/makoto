/- Recover the actual read operands, including both Windows EOF error codes.
   Lift the checked two-read runs to any write schedule and any allocation
   settings that allow both allocations to succeed. -/
import PairNormalEof
import PairNormalHandle
import PairNormalPipe
open Windows
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000

private theorem normal_read {fallback : Nat} {P : Input → Nat → Prop}
    (eof : P .eof fallback)
    (byte : ∀ n : Nat, P (.byte (n % 256)) (n % 256))
    (handle : P (.error 38) fallback) (pipe : P (.error 109) fallback)
    (event : ReadEvent) {n : Nat} (ok : event.value fallback = some n) :
    P event.input n := by
  cases event with
  | eof =>
    cases ok
    exact eof
  | byte b =>
    cases ok
    simpa only [Nat.mod_eq_of_lt b.isLt] using byte b.val
  | error e =>
    simp only [ReadEvent.value] at ok
    split at ok
    · rename_i h
      cases ok
      change P (.error e.val) _
      rcases h with h | h
      · rw [h]
        exact handle
      · rw [h]
        exact pipe
    · contradiction

private theorem normal_pair (a b : ReadEvent) {x y : Nat}
    (first : a.value 23 = some x) (second : b.value 7 = some y) :
    PairNormal a.input b.input x y := by
  refine normal_read (P := fun i n => PairNormal i b.input n y) ?_ ?_ ?_ ?_ a first
  · refine normal_read (P := fun i n => PairNormal .eof i 23 n)
      ?_ checked_pair_eof_byte ?_ ?_ b second
    all_goals unfold PairNormal; decide +kernel
  · intro v
    exact normal_read (P := fun i n => PairNormal (.byte (v % 256)) i (v % 256) n)
      (checked_pair_byte_eof v) (checked_pair_bytes v)
      (checked_pair_byte_handle v) (checked_pair_byte_pipe v) b second
  · refine normal_read (P := fun i n => PairNormal (.error 38) i 23 n)
      ?_ checked_pair_handle_byte ?_ ?_ b second
    all_goals unfold PairNormal; decide +kernel
  · refine normal_read (P := fun i n => PairNormal (.error 109) i 23 n)
      ?_ checked_pair_pipe_byte ?_ ?_ b second
    all_goals unfold PairNormal; decide +kernel

theorem pair_normal (cfg : Scenario) (first second : ReadEvent) (tail : List Input)
    {x y : Nat} (h₁ : first.value 23 = some x) (h₂ : second.value 7 = some y)
    (alloc : (!failsAt cfg 0 && !failsAt cfg 1) = true) :
    Checks program {cfg with input := first.input :: second.input :: tail}
      ⟨[], (x + 256 - y) % 256, [], []⟩ := by
  let events := [first.input, second.input]
  let trigger := {cfg with input := events}
  have agree : Agrees true 2 trigger {input := events} := by
    refine ⟨fun _ => rfl, fun i bound => ?_⟩
    simp at alloc
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact alloc.1
    · exact alloc.2
  have done := normal_pair first second h₁ h₂
  unfold PairNormal at done
  have run := checked_sound trigger done agree
  exact (checks_symbolic (cfg := trigger) parsed_eq run).append tail

#print axioms pair_normal
