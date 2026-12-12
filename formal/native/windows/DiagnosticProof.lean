/- Once a read or allocation failure reaches stderr, replay every possible
   sequence of short writes, stalls and failures through ExitProcess. -/
import DiagnosticGraph
import DiagnosticPrefix
import WriteSeek
import WritePlan

namespace Windows

private theorem diagnostic_edge (p : Image) (cfg : Scenario) (t : State)
    (calls : Nat) (row : List Nat) (rest : List (List Nat))
    (valid : t.pc = .api .writeFile ∧ t.out = [] ∧ t.writeCalls = 0 ∧
        writeSize p t = some row.length ∧ 0 < row.length ∧ row.length ≤ 4096)
    (f : WriteFrame)
    (ok : diagnosticEdge p t row rest (writeReply cfg t.err.length calls row.length) = some f) :
    let w := writeReply cfg t.err.length calls row.length
    f.pending = remainingWrites row rest w ∧ f.state.err = t.err ++ row.take w.count ∧
      step {p with scenario := cfg} (t.prepend [] calls) =
        some (.inr (f.state.prepend [] (calls+1))) := by
  obtain ⟨pc, ho, hc, size, _, le⟩ := valid
  unfold diagnosticEdge at ok
  split at ok
  · rename_i next eq
    split at ok
    · rename_i data
      obtain ⟨_, emitted, cnt⟩ := data
      cases ok
      refine ⟨rfl, emitted, ?_⟩
      unfold step
      have hpc : (t.prepend [] calls).pc = .api .writeFile := pc
      simp only [hpc, write_prepend_calls p cfg t calls _ ho hc size le, eq, Option.map_some,
        prependResult]
      simp only [State.prepend, cnt, Nat.add_zero, List.nil_append]
    · contradiction
  · contradiction

private theorem diagnostic_frame (p : Image) (cfg : Scenario) (live : List Nat)
    (get : Nat → WriteFrame) (size : Nat) (closed : Covered (some p) live get size 0 size)
    (i : Nat) (bound : i < size) (calls : Nat) :
    Finishes {p with scenario := cfg} ((get i).state.prepend [] calls)
      ⟨[], 1, writeOutput cfg (get i).state.err calls (get i).pending, live⟩ := by
  obtain ⟨cs, bounds, ok⟩ := closed i (Nat.zero_le i) (by omega)
  change diagnosticNext p live (get i) = some (cs.map get) at ok
  unfold diagnosticNext at ok
  split at ok
  · rename_i o seek empty
    split at ok
    · rename_i exit
      apply seekWrite_prepend p cfg _ _ _ [] calls _ seek
      simp [empty, exit, writeOutput]
    · contradiction
  · rename_i t row rest seek pending
    split at ok
    · rename_i valid
      obtain ⟨pc, ho, err, hc, n, pos, le⟩ := valid
      obtain ⟨child, edge, inside⟩ := edge_mem ok (reply_mem cfg t.err.length calls _)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp inside
      obtain ⟨remaining, emitted, next⟩ :=
        diagnostic_edge p cfg t calls row rest ⟨pc, ho, hc, n, pos, le⟩ (get j) edge
      apply seekWrite_prepend p cfg _ _ _ [] calls _ seek
      refine Finishes.next next ?_
      have decrease : workLeft (get j).pending < workLeft (get i).pending := by
        rw [remaining, pending]
        exact progress _ _ _
      have ih := diagnostic_frame p cfg live get size closed j (bounds j hj) (calls+1)
      rw [remaining, emitted, err] at ih
      rw [pending, writeOutput]
      exact ih
    · contradiction
  · contradiction
termination_by workLeft (get i).pending
decreasing_by assumption

-- The table's root has to be the actual first write reached from the
-- linked entry, with the full message still pending and empty stderr.
def diagnosticRoot (file : Option Image) (trigger : Scenario)
    (message : List Nat) (root : WriteFrame) : Bool :=
  file.any fun p =>
    decide (beforeWrite {p with scenario := trigger} (initial p) 4096 = some root.state ∧
      root.state.err = [] ∧ root.pending = [message])

def withWrites (trigger cfg : Scenario) : Scenario :=
  {trigger with writes := cfg.writes, writeLimit := cfg.writeLimit, failAfter := cfg.failAfter}

theorem diagnostic_of_graph {file : Option Image} {trigger : Scenario}
    {message live : List Nat} {get : Nat → WriteFrame} {size : Nat}
    (root : diagnosticRoot file trigger message (get 0) = true)
    (positive : 0 < size) (closed : Covered file live get size 0 size)
    (schedule : Scenario) :
    let cfg := withWrites trigger schedule
    Checks file cfg ⟨[], 1, writeOutput cfg [] 0 [message], live⟩ := by
  cases file with
  | none => contradiction
  | some p =>
    simp only [diagnosticRoot, Option.any_some, decide_eq_true_eq] at root
    obtain ⟨entry, empty, pending⟩ := root
    let cfg := withWrites trigger schedule
    have finish := diagnostic_frame p cfg live get size closed 0 positive 0
    have initialCalls : (get 0).state.prepend [] 0 = (get 0).state := by
      simp [State.prepend]
    rw [initialCalls, pending, empty] at finish
    have run := beforeWrite_sound {p with scenario := trigger} cfg (initial p)
      (get 0).state 4096 ⟨[], 1, writeOutput cfg [] 0 [message], live⟩ rfl rfl rfl entry finish
    exact ⟨p, rfl, run, fun _ other => unique other run⟩

end Windows
