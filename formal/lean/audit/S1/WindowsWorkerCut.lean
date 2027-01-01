import HostTypedWorkerJoin
import HostScheduleModel

/-! Locate the final worker tick in the typed replay. The pool clock can
    differ from the saved configuration's clock, including when the worker
    returns on its first tick. The scheduler overwrites it at dispatch. -/
namespace Makoto.S1.Cooperative.Network.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {C S U E : Type} {cur : Raw.Cursor C} {p : Schema.Program} {f : Func}
    {b : Raw.Budget} {eng : Raw.Full.Engine S U E} {cfg : Raw.Config C}
    {s : S} {n : Nat}

private theorem driveCut [DecidableEq U] {out : Raw.Full.Answer C S U}
    (law : Raw.Full.Lawful eng) (plain : Local cur eng p f)
    (ok : Raw.Full.drive cur eng p f b n cfg s = .success out)
    (codes : Codes U) (idle : U) (x : System C U) {q : Raw.Config C}
    (live : x.pool.stop = .live) (seen : x.stack x.pool.current.id = some q)
    (syncClock : {q with ticks := x.pool.spent} = cfg) :
    ∃ pre a last, supply idle out.value out.choices = pre ++ [a] ∧ a.value = out.value ∧
      let z := run cur p b codes x pre
      z.pool.current = x.pool.current ∧ z.pool.rest = x.pool.rest ∧ z.pool.log = x.pool.log ∧
      z.pool.stop = .live ∧ z.stack z.pool.current.id = some last ∧
      (Registry.Simulation.event cur p b z.pool a last).status = .returned := by
  induction n generalizing cfg s out x q with
  | zero => contradiction
  | succ n ih =>
    rw [Raw.Full.drive] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i d effectOk
    have cmd := plain cfg s d effectOk
    have quiet := (noSwitch (cfg := cfg) law effectOk).2
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    · rename_i status absent
      have one := resume (cur := cur) (p := p) (b := b) codes [encode idle d.advice]
        (by simp) live seen
      rw [syncClock] at one
      simp only [run,List.foldl_cons,List.foldl_nil,
        activeRun (cur := cur) (b := b) codes x.pool x.stack idle live cmd quiet rfl status] at one
      cases rest : Raw.Full.drive cur eng p f b n (Raw.step cur p b d.advice cfg).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success r =>
        rw [rest] at ok
        cases ok
        have nonempty := (playback law plain rest codes x.pool.seed idle).1
        have more : r.choices.isEmpty = false := by
          cases h : r.choices with
          | nil => exact False.elim (nonempty h)
          | cons => rfl
        obtain ⟨pre,a,last,splitRun,value,endStep⟩ := ih rest
          (active x.pool x.stack (Raw.step cur p b d.advice cfg).state)
          (q := (Raw.step cur p b d.advice cfg).state) live (by simp [active]) rfl
        refine ⟨encode idle d.advice :: pre,a,last,?_,value,?_⟩
        · simp [supply,more,splitRun]
        · simp only [run,List.foldl_cons,one]
          exact endStep
    · rename_i v status val
      split at ok <;> try contradiction
      cases ok
      refine ⟨[],encode v d.advice,q,rfl,rfl,rfl,rfl,rfl,live,seen,?_⟩
      have what : command cur p q = .ordinary := by rw [← syncClock] at cmd; exact cmd
      have eq : advise x.pool (encode v d.advice) .ordinary =
          {d.advice with moreTasks := !(liveOthers x.pool).isEmpty} := by
        simp only [advise,encode,switches,quiet]
      change (Registry.Simulation.event cur p b x.pool (encode v d.advice) q).status = .returned
      rw [Registry.Simulation.event,what,eq,syncClock,ordinaryStep cmd]
      exact status

variable {fid : Nat} {args : List Raw.Full.Value} {input : Raw.Full.Calls.Oracle}
    {out : Raw.Full.Calls.Good}

theorem returnCut (ok : Raw.Full.Calls.enter p fid args b n input = .success out)
    (codes : Codes Raw.Full.Value) (x : System Raw.Window Raw.Full.Value)
    (live : x.pool.stop = .live)
    (fresh : x.stack x.pool.current.id = Raw.beginAt Raw.machine p fid) :
    ∃ pre a cfg, supply Raw.Full.unit out.value out.choices = pre ++ [a] ∧ a.value = out.value ∧
      let z := run Raw.machine p {b with steps := b.steps + x.pool.spent} codes x pre
      z.pool.current = x.pool.current ∧ z.pool.rest = x.pool.rest ∧ z.pool.log = x.pool.log ∧
      z.pool.stop = .live ∧ z.stack z.pool.current.id = some cfg ∧
      (Registry.Simulation.event Raw.machine p {b with steps := b.steps + x.pool.spent}
        z.pool a cfg).status = .returned := by
  obtain ⟨f,q,m,begins,done⟩ := Raw.Full.Calls.opened ok
  have hit := begins.2.2.1
  have zero : q.ticks = 0 := by
    simp only [Raw.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,_,_,_,rfl⟩ := hit
    rfl
  exact driveCut Raw.Full.Calls.lawful (plain _ _ _) (shift done x.pool.spent) codes
    Raw.Full.unit x live (fresh.trans hit) (by simp [zero])

#print axioms returnCut
end Makoto.S1.Cooperative.Network.Typed
