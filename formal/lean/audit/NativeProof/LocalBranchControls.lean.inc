import LocalBranch

/-!
An inverted conditional with exchanged return arms preserves the
reply. Dropping the negation of the returned bit changes the reply.
Both edits preserve the entire sequence of descriptor assignments.
Only the first edit is run as C.
-/
namespace NativeProof.LocalBranchControls
open LocalFlags (Flags flags)
open LocalControl (Tree Output Guards run)
open LocalBranch (execute expected)

def inverted : Tree :=
@inverted@

def wrong : Tree :=
@wrong@

def toggle (sites : List Nat) (gs : Guards) : Guards :=
  gs.map fun g => if sites.contains g.1 then (g.1,1-g.2) else g

def exchanged (o : Output) := {o with guards := toggle [5] o.guards}

def lostNegation (x : Flags) (o : Output) :=
  if x.ok.isSome then {o with error := !o.error, guards := toggle [6,8] o.guards}
  else o

theorem mutations (x : Flags) :
    run x {} inverted = (execute x).map exchanged ∧
    run x {} wrong = (execute x).map (lostNegation x) := by
  rcases x with ⟨op, hit, _ | ok⟩
  · cases op <;> cases hit <;> decide +kernel
  · cases op <;> cases hit <;> cases ok <;> decide +kernel

-- On insert misses both projections reach a different branch. The
-- first edit returns the original status, the second the opposite.
theorem detected (ok : Bool) :
    let x : Flags := ⟨true,false,some ok⟩
    let o := expected x
    run x {} inverted = some (exchanged o) ∧ run x {} wrong = some (lostNegation x o) ∧
    (exchanged o).guards ≠ o.guards ∧ (lostNegation x o).guards ≠ o.guards ∧
    (exchanged o).error = o.error ∧ (lostNegation x o).error ≠ o.error := by
  cases ok <;> decide +kernel

theorem unchanged (x : Flags) (o : Output) (env : LocalCode.Inputs)
    (ran : execute x = some o) :
    let words := fun (p : Output) => LocalCode.run env [] p.path
    (run x {} inverted).bind words = words o ∧
    (run x {} wrong).bind words = words o := by
  dsimp only
  rw [(mutations x).1, (mutations x).2, ran, Option.map_some, Option.map_some]
  constructor
  · rfl
  · unfold lostNegation
    split <;> rfl

theorem coverage :
    (flags.filter fun x => (exchanged (expected x)).guards != (expected x).guards).length = 15 ∧
    (flags.filter fun x => (lostNegation x (expected x)).error != (expected x).error).length = 15 := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``mutations
  checkNativeProofAxioms ``detected
  checkNativeProofAxioms ``unchanged
  checkNativeProofAxioms ``coverage

end NativeProof.LocalBranchControls
