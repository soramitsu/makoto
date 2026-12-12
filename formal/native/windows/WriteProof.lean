/- A finite set closed under every possible write response establishes
   termination and the exact observation for every schedule. -/
import Entries
import WriteSeek
import WritePlan

namespace Windows

private theorem edge_sound (p : Image) (cfg : Scenario) (t : State)
    (out : List Nat) (calls : Nat) (row : List Nat) (rest : List (List Nat))
    (valid : t.pc = .api .writeFile ∧ t.out = [] ∧ t.err = [] ∧ t.writeCalls = 0 ∧
        writeSize p t = some row.length ∧ 0 < row.length ∧ row.length ≤ 4096)
    (f : WriteFrame)
    (ok : writeEdge p t row rest (writeReply cfg out.length calls row.length) = some f) :
    let w := writeReply cfg out.length calls row.length
    f.pending = remainingWrites row rest w ∧
      step {p with scenario := cfg} (t.prepend out calls) =
        some (.inr (f.state.prepend (out ++ row.take w.count) (calls+1))) := by
  obtain ⟨pc, ho, he, hc, size, _, le⟩ := valid
  unfold writeEdge at ok
  split at ok
  · rename_i next eq
    split at ok
    · rename_i data
      obtain ⟨emitted, _, cnt⟩ := data
      cases ok
      refine ⟨rfl, ?_⟩
      unfold step
      have hpc : (t.prepend out calls).pc = .api .writeFile := pc
      simp only [hpc, write_prepend p cfg t out calls _ ho he hc size le, eq, Option.map_some,
        prependResult]
      simp only [State.prepend, emitted, cnt, Nat.add_zero, List.append_nil]
    · contradiction
  · contradiction

private theorem frame_sound (p : Image) (cfg : Scenario) (frames : List WriteFrame)
    (closed : frames.all (frameOk p frames) = true)
    (f : WriteFrame) (mem : f ∈ frames) (out : List Nat) (calls : Nat) :
    Finishes {p with scenario := cfg} (f.state.prepend out calls)
      ⟨writeOutput cfg out calls f.pending, 0, [], []⟩ := by
  have ok := List.all_eq_true.mp closed f mem
  unfold frameOk writeNext at ok
  split at ok
  · rename_i o seek empty
    split at ok
    · rename_i exit
      apply seekWrite_prepend p cfg _ _ _ out calls _ seek
      simp [empty, exit, writeOutput]
    · contradiction
  · rename_i t row rest seek pending
    split at ok
    · rename_i valid
      cases h : (writeResponses row.length).mapM (writeEdge p t row rest) with
      | none => simp [h] at ok
      | some children =>
        rw [h] at ok
        change children.all (fun child => decide (child ∈ frames)) = true at ok
        obtain ⟨child, edge, inside⟩ := edge_mem h (reply_mem cfg out.length calls _)
        have member := of_decide_eq_true (List.all_eq_true.mp ok child inside)
        obtain ⟨remaining, next⟩ := edge_sound p cfg t out calls row rest valid child edge
        apply seekWrite_prepend p cfg _ _ _ out calls _ seek
        refine Finishes.next next ?_
        let w := writeReply cfg out.length calls row.length
        have decrease : workLeft child.pending < workLeft f.pending := by
          rw [remaining, pending]
          exact progress _ _ _
        have ih := frame_sound p cfg frames closed child member (out ++ row.take w.count) (calls+1)
        rw [remaining] at ih
        rw [pending, writeOutput]
        exact ih
    · contradiction
  · contradiction
termination_by workLeft f.pending
decreasing_by assumption

theorem writes_of_graph {file : Option Image} {rows : List (List Nat)} {frames : List WriteFrame}
    (ok : graphOk file rows frames = true) (cfg : Scenario) :
    Checks file cfg ⟨writeOutput cfg [] 0 rows, 0, [], []⟩ := by
  cases file with
  | none => contradiction
  | some p =>
    simp only [graphOk, graphRoot, framePart, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at ok
    have run := frame_sound p cfg frames ok.2 _ ok.1 [] 0
    exact ⟨p, rfl, run, fun _ other => unique other run⟩

end Windows
