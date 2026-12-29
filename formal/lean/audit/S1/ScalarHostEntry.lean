import ScalarHostRelease

/-! The original scalar entry route keeps the complete main scan,
    table projection and automatic choice of mode and plans. -/

namespace Makoto.S1.ScalarHost
open NativeProof RuntimeRefinement RuntimeTrace RuntimeMachine HostMatrixSource
open EvidenceReplay DirectAffineGoal
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Bridge CoreVC CoreVC.Native CoreVC.Native.Published Windows

def entryGoals (p : Schema.Program) : Option (List Goal) := do
  let i ← p.entry
  let f ← p.fns[i]?
  let code ← Entry.program f
  Entry.scan p f code []
  let ds := Entry.table p i f
  let gs ← (Auto.mode ds).goals ds 32
  guard (Entry.shape p i f)
  guard (Entry.inventory p i f gs)
  return gs

theorem entryCorrect (p : Schema.Program) (gs : List Goal) (generated : entryGoals p = some gs)
    (valid : Valid gs) : Entry.Correct p := by
  simp only [entryGoals,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at generated
  obtain ⟨i,entry,f,pos,code,seen,_,safe,_,_,_,shape,_,inv,rfl⟩ := generated
  simp [guard] at shape inv
  exact Entry.main entry pos shape seen safe
    (Auto.outcomes (Verify.execute (inv := ⟨2,_,_⟩) inv valid))

def entry : Route :=
  ⟨entryGoals,Auto.suggest,Entry.Correct,entryCorrect⟩

theorem entryTotal {calls : RuntimeRefinement.Calls} {prelude : Bytes} {x : Package}
    (src : Source calls) (ok : Released entry calls prelude x) :
    (∃ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p) ∧
    ∀ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p → Entry.Correct p :=
  total src ok

run_cmd do
  checkNativeProofAxioms ``entryTotal

end Makoto.S1.ScalarHost
