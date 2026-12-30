import HostMixedShutdownWorkerTiming

/-! Project the successful call interpreter replay to the actual
    source cursor. Timing uses just its returned control trace. -/
namespace Makoto.S1.EchoLock.Record.Clock
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {c : C} {P : Nat → Prop}
    {xs ys : Raw.Block} {t i lo hi u v : Nat} {sp : Span} {k : K}
    {up : Raw.Frame Raw.Block} {test : Operand} {stmt : Stmt}

variable {n : Nat} {f g : Func} {fp gp : Spans} {o : Calls.Good}
    {args : List Raw.Full.Value}

theorem success {α σ β ε : Type} {cur : Raw.Cursor α} {m : Engine σ β ε}
    {state : Config α} {s : σ} {out : Answer α σ β}
    (hit : drive cur m p f b n state s = .success out) :
    Raw.run cur p b state out.choices = (.returned,out.state) := by
  induction n generalizing state s out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at hit
    dsimp only at hit
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    rename_i d _
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    · rename_i status _
      cases rest : drive cur m p f b n (Raw.step cur p b d.advice state).state d.data with
      | rejected => rw [rest] at hit; contradiction
      | success q =>
        rw [rest] at hit
        cases hit
        simp [Raw.run,status,continuing]
        exact ih rest
    rename_i _ status _
    split at hit <;> try contradiction
    cases hit
    simp [Raw.run,status,continuing]

theorem ticks (shape : Shape p f g fp gp)
    (ran : Calls.enter p 13 args b n = .success o) : Range o.state.ticks := by
  let c : Config Window := ⟨Raw.start machine 13 (closureCode fp),[],0⟩
  have start : beginAt machine p 13 = some c := by simp [beginAt,shape.root,shape.rootCode,c]
  simp only [Calls.enter,start,shape.root] at ran
  split at ran <;> try contradiction
  split at ran <;> try contradiction
  have run := success ran
  have proj := projects machine p b c o.choices
  rw [run] at proj
  have same : erase machine c = ⟨Raw.start source 13 (closureCode fp),[],0⟩ := by
    simp [erase,c,eraseStart]
  rw [same] at proj
  exact callback shape o.choices (erase machine o.state) proj.symm

#print axioms success
#print axioms ticks

end Makoto.S1.EchoLock.Record.Clock
