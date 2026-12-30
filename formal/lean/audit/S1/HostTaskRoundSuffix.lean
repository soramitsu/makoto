import HostTaskRoundRoster

/-! In any running suffix, every new task has a particular successful
    grant on the path. Completed workers keep their value even across
    later grants. This statement allows each individual scheduler tick
    to pick any enabled task, including during a parent conversion. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Cycle (Stamp)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Mutex.Machine} {r t u : Mutex.Table}
    {i j tag : Nat} {q w : Mutex.Start} {s : Stamp}
    {a : HostBox.Request emptyObs} {ds : Schedule}

variable {xs : List (Nat × Mutex.Act)} {bs : List UInt8}

structure Issuance (p : Schema.Program) (m : Mutex.Machine) (r t : Mutex.Table) (j : Nat) : Prop where
  path : ∃ b u i tag q child k,
    Tasks.Reachable m (.running r) (.running b) ∧
    b.tasks.next = j ∧ b.tasks.read j = none ∧ b.tasks.read i = some (.live tag q) ∧
    m.dispatch q = .spawn 14 child k ∧ Born p q child ∧
    Tasks.Fire m b i tag (m.dispatch q) (.running u) ∧
    u.tasks.next = j + 1 ∧ u.tasks.read j = some (.live 14 child) ∧
    Tasks.Reachable m (.running u) (.running t)

theorem Issuance.later (prior : Issuance p m r t j)
    (step : Tasks.Step m (.running t) (.running u)) : Issuance p m r u j := by
  obtain ⟨_,_,_,_,_,_,_,path,atJ,free,active,offer,born,fire,inc,added,rest⟩ := prior.path
  exact ⟨_,_,_,_,_,_,_,path,atJ,free,active,offer,born,fire,inc,added,.step rest step⟩

structure Suffix (p : Schema.Program) (m : Mutex.Machine) (r t : Mutex.Table) : Prop where
  last : Roster t
  grows : r.tasks.next ≤ t.tasks.next
  retained : ∀ j value, r.tasks.read j = some (.done 14 value) →
    t.tasks.read j = some (.done 14 value)
  issued : ∀ j, r.tasks.next ≤ j → j < t.tasks.next → Issuance p m r t j

theorem Log.suffixOf (birth : ∀ q, BirthAction p q (m.dispatch q)) (path : Log m r xs t) (before : Roster r) :
    Suffix p m r t := by
  induction path with
  | start => exact ⟨before,Nat.le_refl _,fun _ _ h => h,fun _ lo hi => by omega⟩
  | @record t u i tag q xs prior active fire ih =>
    have delta := mutation (birth _) (ih.last.active active).2.1 fire
    have order := ih.grows
    refine ⟨delta.forward ih.last active,?_,?_,?_⟩
    · rcases delta.next with ⟨same,_⟩ | ⟨inc,_⟩ <;> omega
    · exact fun j v done => delta.retains ih.last active (ih.retained j v done)
    · intro j low high
      by_cases old : j < t.tasks.next
      · exact (ih.issued j low old).later (.schedule active fire)
      rcases delta.next with ⟨same,_⟩ | ⟨inc,c,k,offer,born,added⟩
      · omega
      have atJ : t.tasks.next = j := by omega
      subst j
      exact ⟨t,u,i,tag,q,c,k,prior.reachable,rfl,ih.last.empty _ (Nat.le_refl _),active,
        offer,born,fire,inc,added,.refl⟩

theorem Log.suffix (path : Log (fullDriver p a) r xs t) (before : Roster r) :
    Suffix p (fullDriver p a) r t :=
  path.suffixOf (fun _ => dispatchBirth) before

theorem runningSuffix (path : Tasks.Reachable (fullDriver p a) (.running r) (.running t))
    (before : Roster r) : Suffix p (fullDriver p a) r t := by
  obtain ⟨_,logged⟩ := logExists path
  exact logged.suffix before

theorem suffixFromBytes (ok : release bs a [] = some (p,r))
    (path : Tasks.Reachable (fullDriver p a) (.running r) (.running t)) :
    (∀ x, Raw.Represents bs x ↔ x = p) ∧ Roster t ∧
    (∀ j, 2 ≤ j → j < t.tasks.next → Issuance p (fullDriver p a) r t j) ∧
    ∃ q f c st, Dispatch.read bs a = .handoff q ∧ Opening p a q f c st ∧
      Reach p f a (tailDriver p a) (origin a f c st) (.jobs (.running t)) := by
  obtain ⟨repr,run,_⟩ := complete ok
  have suffix := runningSuffix path run.workers.roster
  have initial : r.tasks.next = 2 := run.inventory.1
  refine ⟨repr,suffix.last,by rw [← initial]; exact suffix.issued,?_⟩
  obtain ⟨z,g,c,s,b,start,setup,trace⟩ := run.entry
  have dec : Raw.decodeAll bs = some p := by
    simp only [release,EchoLock.decodeExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Calls.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨_,dec,_,_,_,_,rfl,_⟩ := ok
    exact dec
  have read : Dispatch.read bs a = .handoff z := by
    simp only [Dispatch.read,EchoLock.decodeExact,dec,Dispatch.handoff.mpr ⟨g,c,s,start⟩]
  exact ⟨z,g,c,s,read,start,start.runs
    (Growth.append (Growth.append setup trace.endpoints.2.2.1) path)⟩

#print axioms Log.suffixOf
#print axioms Issuance.later
#print axioms Log.suffix
#print axioms runningSuffix
#print axioms suffixFromBytes

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
