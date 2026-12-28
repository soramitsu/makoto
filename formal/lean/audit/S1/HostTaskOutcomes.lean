import HostTaskLaunch

/-! Separate spawn refusal from successful allocation. Once a worker
    exists, the parent must return a worker result even if the fallback
    fails the worker predicate. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Fork
open Schema Raw.Full HostLive HostBox
open Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {obs : Obs} {p : Schema.Program} {a : Input} {fallback : Nat} {test : Nat → Prop}

abbrev Run (obs : Obs) := Tasks.State (Frame Pc) (Payload obs) Raw.Full.Fault

def boot (obs : Obs) : Run obs := Tasks.initial 0 (.task .start)
def granted (obs : Obs) : Run obs :=
  .running ⟨(Tasks.Table.empty.push (.live 0 (.task (.wait 2)))).push (.live 1 (.task .worker)),
    Tasks.Table.empty⟩

variable [DecidableEq (Payload obs)]

theorem spawn :
    Tasks.Step (machine p (driver a fallback obs)) (boot obs) (granted obs) := by
  let r : Tasks.Pool (Frame Pc) (Payload obs) :=
    ⟨Tasks.Table.empty.push (.live 0 (.task .start)),Tasks.Table.empty⟩
  have eq : granted obs =
      Tasks.State.running {r with tasks :=
        (r.resume 1 0 (.task (.wait 2))).tasks.push (.live 1 (.task .worker))} := by
    simp only [granted,r,Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.put,Tasks.Table.empty]
    congr 4
    funext j
    split <;> simp_all
  rw [eq]
  exact .schedule (i := 1) (t := 0) (q := .task .start) rfl .spawnYes

theorem refused :
    Tasks.Reachable (machine p (driver a fallback obs)) (boot obs) (.exit (.value fallback)) :=
  .step (.step .refl (.schedule (i := 1) (t := 0) (q := .task .start) rfl .spawnNo))
    (.schedule (i := 1) (t := 0) (q := .task (.done fallback)) rfl (.exit rfl))

theorem joined {v : Payload obs} (run : valid p a obs test)
    (trace : Tasks.Reachable (machine p (driver a fallback obs)) (granted obs) (.exit v)) :
    ∃ z, v = .value z ∧ test z := by
  let S := invariant fallback test obs false
  have rules : Tasks.AllGoals (machine p (driver a fallback obs)) (spec p (driver a fallback obs) S) :=
    (derived (obligations (before := false) run)).1
  have good : ∀ out, Tasks.Reachable (machine p (driver a fallback obs)) (granted obs) out →
      out.valid (spec p (driver a fallback obs) S) 0 := by
    intro out path
    induction path with
    | refl =>
      exact ⟨((Tasks.Table.valid_empty _).push ⟨fun _ => rfl,rfl⟩).push
        ⟨fun eq => by change 2 = 1 at eq; contradiction,rfl⟩,Tasks.Table.valid_empty _⟩
    | step _ move ih => exact move.preserves rules ih
  have ok := good _ trace
  cases v with
  | offer => contradiction
  | value z =>
    change false = true ∧ z = fallback ∨ test z at ok
    exact ⟨z,rfl,ok.resolve_left (by simp)⟩

theorem attainable (run : valid p a obs test) (fallback : Nat) :
    ∃ z, Tasks.Reachable (machine p (driver a fallback obs))
      (granted obs) (.exit (.value z)) ∧ test z := by
  have done := (total (fallback := fallback) run).2
  obtain ⟨v,trace,_⟩ := Tasks.Bound.reaches (done.2 _ spawn)
  obtain ⟨z,rfl,valid⟩ := joined run trace
  exact ⟨z,trace,valid⟩

theorem outcomes {x : Nat} (run : valid p a obs (· = x)) (z : Nat) :
    Tasks.Reachable (machine p (driver a fallback obs)) (boot obs) (.exit (.value z)) ↔
      z = fallback ∨ z = x := by
  constructor
  · intro path
    obtain ⟨v,eq,h⟩ := result run path
    cases eq
    exact h
  · rintro (rfl | rfl)
    · exact refused
    · obtain ⟨_,path,rfl⟩ := attainable run fallback
      have prepend (out : Run obs) (tail : Tasks.Reachable (machine p (driver a fallback obs))
          (granted obs) out) :
          Tasks.Reachable (machine p (driver a fallback obs)) (boot obs) out := by
        induction tail with
        | refl => exact .step .refl spawn
        | step _ move ih => exact .step ih move
      exact prepend _ path

#print axioms joined
#print axioms outcomes
end Makoto.S1.HostReserve.VC.Scheduled.Fork
