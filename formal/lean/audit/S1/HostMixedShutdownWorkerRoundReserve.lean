import HostMixedShutdownGuardsCredit

/-! Account for the first receive at every worker allowance covering
    the scanned closure, its callback reserve and the direct exit. -/
namespace Makoto.S1.Raw.EchoBudget
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Budget}

/-- Check declaration 14 against a supplied worker allowance. -/
def fundedWorker (p : Schema.Program) (b : Budget) :=
  decide (4 ≤ b.depth ∧ 28 ≤ b.steps) &&
  (quoteWorker p).any (fun n => decide (n ≤ b.steps))

theorem allowance (ok : fundedWorker p b = true) : 4 ≤ b.depth ∧ 28 ≤ b.steps := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

theorem quoted (ok : fundedWorker p b = true) :
    ∃ c, beginAt source p 14 = some c ∧ Paid p b {} c := by
  have depth := (allowance ok).1
  obtain ⟨_,cost⟩ := Bool.and_eq_true_iff.mp ok
  simp only [quoteWorker,Option.bind_eq_bind,Option.any_eq_true,
    Option.bind_eq_some_iff,decide_eq_true_eq] at cost
  obtain ⟨n,⟨f,slot,body,code,scannedCode⟩,le⟩ := cost
  refine ⟨⟨start source 14 body,[],0⟩,by simp [beginAt,slot,code],?_⟩
  have result := scanned p 256 _ _ _ _ scannedCode
  exact ⟨3,n+0,0,.block result .empty,.empty,by simpa using le,by change 0 + 3 < b.depth;omega⟩

open HostLive.StaticFlow.CellStep
open Mutex.Accept
open Raw.Full Raw.Full.Goal
variable {q z w : Mutex.Start} {f g frame sender : Func} {decl : Out}
    {x y : Int} {body : EchoStart.Body} {sp : Span}
    {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}

theorem fundedEntry [Meaning] (ok : fundedWorker p b = true)
    (issued : Continuous.Duration.SharedEntry.Prefix p f g decl body b x y z q w) :
    ∃ t, Paid p b t (erase machine w.ctrl) := by
  have carried := issued.transferred.carried
  obtain ⟨_,found,paid⟩ := quoted ok
  rw [← initial machine,carried.boot,Option.map_some] at found
  cases found
  have inside : Within {} (erase machine q.ctrl) {} := by
    obtain ⟨_,_,_,_,_,_,start,_⟩ := carried.controls
    rw [start]
    trivial
  have after := advance paid inside
  rw [carried.ran] at after
  exact ⟨_,after.2 rfl⟩

namespace Guards

theorem fundedOpen [Meaning] (ok : fundedWorker p b = true)
    (issued : Continuous.Duration.SharedEntry.Prefix p f g decl body b x y z q w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (store : Full.Store) :
    Ready p b first (Continuous.Duration.SharedEntry.opened w body x store) := by
  refine ⟨afterFirst,firstBound,?_⟩
  obtain ⟨⟨here,stack⟩,paid⟩ := fundedEntry ok issued
  obtain ⟨_,args,u,v,_,_,_,start,_⟩ := issued.transferred.carried.controls
  obtain ⟨_,atLoop⟩ := point.loop
  obtain ⟨size,_⟩ := List.getElem?_eq_some_iff.mp atLoop
  have wide : 15 ≤ body.loop.body.length := by
    simp only [EchoStart.Loop.body,List.length_append,List.length_cons,List.length_nil]
    omega
  obtain ⟨depth,n,m,code,prev,room,frames⟩ := paid
  simp only [erase,start,Child.after,eraseFrame,HostLive.EchoClosure.caller,
    Raw.start,machine,List.map_cons,List.map_nil,eraseCont,List.drop_zero] at code prev room frames
  cases code with
  | block main tail =>
    cases tail
    obtain ⟨cost,held,low⟩ := innerBudget main wide
    cases prev with
    | push last remaining =>
      cases remaining
      cases last with
      | block closure rest =>
        cases rest
        simp only [Continuous.Duration.SharedEntry.opened,WorkerTurn.install,EchoStart.cursor,start]
        refine ⟨depth,cost,_,held,.push (.block closure .empty) .empty,?_,?_⟩
        · change 22 + cost + _ ≤ b.steps
          omega
        exact frames

#print axioms fundedOpen
end Guards
#print axioms allowance
#print axioms quoted
#print axioms fundedEntry
end Makoto.S1.Raw.EchoBudget
