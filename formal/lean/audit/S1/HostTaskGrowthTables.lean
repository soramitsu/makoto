import HostTaskGrowthOutcome

/-! Start at the actual decoded handoff, use one table per first
    reply for both subsequent choices, and retain the exact states
    up to the selected deadline in the combined execution. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {bs : List UInt8} {p : Schema.Program} {yes allow : Bool}
    {q v u w : Mutex.Start} {r t last : Mutex.Table} {i : Nat} {x : Int}

def exactAt (p : Schema.Program) (r : Mutex.Table) (yes allow : Bool) : Bool :=
  match Coverage.execute (current p) (.running r) (more yes allow) with
  | some (.running t) =>
    match t.tasks.read 1 with
    | some (.live 10 v) => roster t yes allow && (exactTurn p v yes allow).isSome
    | _ => false
  | _ => false

def tables (p : Schema.Program) (q : Mutex.Start) (yes : Bool) : Bool :=
  (common p q yes).any fun r => r.tasks.next == firstFree yes &&
    exactAt p r yes false && exactAt p r yes true

def packet (bs : List UInt8) : Option Schema.Program := do
  let p ← EchoLock.decode bs
  guard (p.package == "echo" && p.entry == some 10)
  let .handoff q := Dispatch.start p input | none
  guard (tables p q false && tables p q true)
  return p

theorem Outcome.path (h : Outcome p t v yes allow last u) :
    Tasks.Reachable (fresh p) (.running t) (.running last) := by
  have steps := h.precise
  split at steps
  · exact .step .refl steps.2.1
  rw [steps.1];exact .refl

theorem exactTable (ok : exactAt p r yes allow = true) :
    ∃ t v last u, Tasks.Reachable (current p) (.running r) (.running t) ∧
      Roster t yes allow ∧ Outcome p t v yes allow last u := by
  unfold exactAt at ok
  split at ok <;> try contradiction
  rename_i pool path
  split at ok <;> try contradiction
  rename_i parent live
  obtain ⟨held,done⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨u,go⟩ := Option.isSome_iff_exists.mp done
  obtain ⟨last,out⟩ := outcome live held go
  exact ⟨pool,parent,last,u,Coverage.replayed path .refl,rostered held,out⟩

variable {f : Func} {c : Raw.Config Raw.Window} {s : Store}

theorem selected (start : Opening p input q f c s) (ok : tables p q yes = true) :
    ∃ r, Shared p q r ∧ r.tasks.next = firstFree yes ∧
      ∀ allow, ∃ t v last u,
        Reach p f input (recovered p) (origin input f c s) (.jobs (.running t)) ∧
        Roster t yes allow ∧ Outcome p t v yes allow last u ∧
        Reach p f input (recovered p) (origin input f c s) (.jobs (.running last)) := by
  obtain ⟨r,ran,ok⟩ := (Option.any_eq_true ..).mp ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨cursor,deny⟩,grant⟩ := ok
  have first := shared ran
  refine ⟨r,first,cursor,?_⟩
  intro allow
  have each : exactAt p r yes allow = true := by cases allow;exact deny;exact grant
  obtain ⟨t,v,last,u,next,roster,exactHit⟩ := exactTable each
  have pre := (compatible p).path (append first.long next) (by simp)
  exact ⟨t,v,last,u,start.runs pre,roster,exactHit,start.runs (append pre exactHit.path)⟩

theorem allTables (ok : packet bs = some p) :
    (∀ z, Raw.Represents bs z ↔ z = p) ∧
    ∃ q f c s, Dispatch.read bs input = .handoff q ∧ Opening p input q f c s ∧
      ∀ yes, ∃ r, Shared p q r ∧ r.tasks.next = firstFree yes ∧
        ∀ allow, ∃ t v last u,
          Reach p f input (recovered p) (origin input f c s) (.jobs (.running t)) ∧
          Roster t yes allow ∧ Outcome p t v yes allow last u ∧
          Reach p f input (recovered p) (origin input f c s) (.jobs (.running last)) := by
  simp only [packet,EchoLock.decodeExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Bool.and_eq_true] at ok
  obtain ⟨prog,dec,_,_,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i q seen
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,⟨deny,grant⟩,rfl⟩ := ok
  obtain ⟨f,c,s,start⟩ := Dispatch.handoff.mp seen
  have read : Dispatch.read bs input = .handoff q := by
    simp only [Dispatch.read,EchoLock.decodeExact,dec,seen]
  exact ⟨Raw.uniqueAt dec,q,f,c,s,read,start,fun b => by
    cases b;exact selected start deny;exact selected start grant⟩

theorem deadline (ok : packet bs = some p) :
    Coverage.FailedRun bs p input (recovered p) .limit := by
  obtain ⟨_,q,f,c,s,read,start,all⟩ := allTables ok
  obtain ⟨_,_,_,both⟩ := all true
  obtain ⟨_,_,_,_,_,_,ending,ran⟩ := both true
  exact Coverage.failedAction read (start.exactTasks.mp ran) ending.live ending.denied

#print axioms Outcome.path
#print axioms exactTable
#print axioms selected
#print axioms allTables
#print axioms deadline
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
