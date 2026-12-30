import HostTypedParent

/-! Task-pool identities are allocated consecutively. A successful
    lock or atomic update may change the payload but never the kind,
    tag or index. Track this property for all allocated cells. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
open Mutex.Accept.WorkerTurn (Config Mem)
namespace SharedFrames

variable {p : Schema.Program} {worker caller : Raw.Budget} {b : Raw.Budget} {q v w u z : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}
variable {act : Mutex.Act} {xs : List Nat} {c : Config} {a : HostBox.Request emptyObs}


abbrev Registry := Tasks.Table (Tasks.Cell Raw.Full.Value)

def Dense (c : Registry) :=
  c.Valid (fun _ item => ListenerFrames.Cell item) ∧
  ∀ i, 1 ≤ i → i < c.next → ∃ item, c.read i = some item

def Retains (c d : Registry) :=
  c.next ≤ d.next ∧ ∀ i kind tag old, c.read i = some ⟨kind,tag,old⟩ →
    ∃ value, d.read i = some ⟨kind,tag,value⟩

variable {l h g : Registry} {x : Tasks.Cell Raw.Full.Value}

theorem Retains.refl (c : Registry) : Retains c c :=
  ⟨Nat.le_refl _,fun _ _ _ _ hit => ⟨_,hit⟩⟩

theorem Retains.trans (a : Retains l h) (b : Retains h g) : Retains l g := by
  refine ⟨Nat.le_trans a.1 b.1,?_⟩
  intro k kind tag old hit
  obtain ⟨value,next⟩ := a.2 _ _ _ _ hit
  exact b.2 _ _ _ _ next

theorem insert (dense : Dense l) (item : ListenerFrames.Cell x) :
    l.read l.next = none ∧ Dense (l.push x) ∧ Retains l (l.push x) := by
  have fresh : l.read l.next = none := by
    cases hit : l.read l.next with
    | none => rfl
    | some _ => exact absurd (dense.1.2 _ _ hit).1.2 (Nat.lt_irrefl _)
  refine ⟨fresh,⟨dense.1.push item,?_⟩,Nat.le_succ _,?_⟩
  · intro k pos lt
    change k < l.next + 1 at lt
    by_cases eq : k = l.next
    · exact ⟨x,by simp [Tasks.Table.push,Tasks.Table.put,eq]⟩
    obtain ⟨c,hit⟩ := dense.2 k pos (by omega)
    exact ⟨c,by simp [Tasks.Table.push,Tasks.Table.put,eq,hit]⟩
  intro k kind tag old hit
  have ne := Nat.ne_of_lt (dense.1.2 _ _ hit).1.2
  exact ⟨old,by simp [Tasks.Table.push,Tasks.Table.put,ne,hit]⟩

theorem replace {kind : Tasks.Kind} {old value : Raw.Full.Value} (dense : Dense l)
    (hit : l.read i = some ⟨kind,tag,old⟩) (ok : ListenerFrames.Cell ⟨kind,tag,value⟩) :
    let d := l.put i (some ⟨kind,tag,value⟩)
    Dense d ∧ Retains l d := by
  refine ⟨⟨dense.1.replace hit ok,?_⟩,Nat.le_refl _,?_⟩
  · intro j pos lt
    by_cases eq : j = i
    · exact ⟨⟨kind,tag,value⟩,by simp [Tasks.Table.put,eq]⟩
    simpa only [Tasks.Table.put,if_neg eq] using dense.2 j pos lt
  intro j k t v prior
  by_cases eq : j = i
  · subst j
    cases prior.symm.trans hit
    exact ⟨value,by simp [Tasks.Table.put]⟩
  exact ⟨v,by simp [Tasks.Table.put,eq,prior]⟩

theorem fire (wrap : m.wrap 3 = AtomicWords.add) (ok : ListenerFrames.Good p q act)
    (dense : Dense r.cells) (go : Tasks.Fire m r i tag act (.running t)) :
    Dense t.cells ∧ Retains r.cells t.cells := by
  cases go with
  | newCell => exact (insert dense ok.1).2
  | intoInner => exact False.elim ok
  | withLock hit _ => exact replace dense hit (fun h => by contradiction)
  | atomic hit =>
    obtain ⟨rfl,update⟩ := ok
    apply replace dense hit
    intro _
    rw [wrap]
    exact (update _ ((dense.1.2 _ _ hit).2 rfl)).2
  | _ => exact ⟨dense,Retains.refl _⟩

#print axioms Retains.refl
#print axioms Retains.trans
#print axioms insert
#print axioms replace
#print axioms fire
end SharedFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
