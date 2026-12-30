import HostTaskGrowthWindow

/-! Lift each selected branch through the actual prelude to a
    mixed execution. All later extensions preserving non-limit actions
    inherit these paths, even when they handle the next caller turn. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant inputsAt)
open Coverage (replayed)
open Coverage.EchoLimit (fixedInput turns)
variable {yes allow : Bool} {q v : Mutex.Start} {r t : Mutex.Table}


def verify (bs : List UInt8) : Option Schema.Program := do
  let p ← EchoLock.decode bs
  guard (p.package == "echo" && p.entry == some 10)
  let .handoff q := Dispatch.start p input | none
  guard (branch p q false && branch p q true)
  return p

structure Receipt (bs : List UInt8) (p : Schema.Program) (q : Mutex.Start)
    (f : Func) (c : Raw.Config Raw.Window) (s : Store) : Prop where
  bytes : Dispatch.read bs input = .handoff q
  opening : Opening p input q f c s
  selected : ∀ yes, ∃ r, Shared p q r ∧ ∀ allow, Second p r yes allow

theorem verifyAll (ok : verify bs = some p) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧
    ∃ q f c s, Receipt bs p q f c s := by
  simp only [verify,EchoLock.decodeExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Bool.and_eq_true] at ok
  obtain ⟨prog,dec,_,_,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i q seen
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,⟨deny,yes⟩,rfl⟩ := ok
  obtain ⟨f,c,s,start⟩ := Dispatch.handoff.mp seen
  have read : Dispatch.read bs input = .handoff q := by
    simp only [Dispatch.read,EchoLock.decodeExact,dec,seen]
  exact ⟨Raw.uniqueAt dec,q,f,c,s,read,start,fun b => by
    cases b; exact both deny; exact both yes⟩

variable {c : Raw.Config Raw.Window} {s : Store} {k : Mutex.Machine}

theorem Receipt.prefix (record : Receipt bs p q f c s)
    (h : Extends (increased p allowance) k) (yes allow : Bool) :
    ∃ t v, Reach p f input k (origin input f c s) (.jobs (.running t)) ∧
      t.tasks.read 1 = some (.live 10 v) ∧ v.ctrl.ticks = endAt yes ∧
      spent Raw.machine allowance v.ctrl = !yes ∧
      (t.tasks.read (firstFree yes)).isSome = allow ∧
      (current p).dispatch v = .fault .limit := by
  obtain ⟨r,first,all⟩ := record.selected yes
  obtain ⟨t,v,after,live,tick,bound,_,_,slot,_,stop⟩ := (all allow).arrived
  have ran : Tasks.Reachable (current p) (Tasks.initial 10 q) (.running t) := by
    have concat : ∀ {x}, Tasks.Reachable (current p) (.running r) x →
        Tasks.Reachable (current p) (Tasks.initial 10 q) x := by
      intro x path
      induction path with
      | refl => exact first.long
      | step _ go ih => exact .step ih go
    exact concat after
  exact ⟨t,v,record.opening.runs ((h.through _ _ _).path ran (by simp)),live,tick,bound,slot,stop⟩

theorem Receipt.unhandled (record : Receipt bs p q f c s) :
    Coverage.FailedRun bs p input (increased p allowance) .limit := by
  obtain ⟨t,v,ran,live,_,_,_,bad⟩ := record.prefix (.identity _) true true
  exact Coverage.failedAction record.bytes (record.opening.exactTasks.mp ran) live bad


#print axioms verifyAll
#print axioms Receipt.prefix
#print axioms Receipt.unhandled
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
