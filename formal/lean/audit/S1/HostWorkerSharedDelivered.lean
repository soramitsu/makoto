import HostWorkerSharedIssued
import HostTaskClockFork

/-! The child constructed by the local prefix really is the one
    issued at the first fork. Both scheduler orders can reach this
    same service frame, with the original table of shared cells. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {bs : List UInt8}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {d : Clock.Delivery}

theorem matched {x : Int} {q w : Start}
    (ready : Clock.Prepared bs p a s b d)
    (same : provisionedChild b d = Child.root b d.issued duo x 0 d.child.ctrl)
    (spawn : Child.spawn p b d.issued duo x 0 = some q)
    (enter : Child.enter p b q = some w) :
    q = provisionedChild b d ∧ w = d.service := by
  rw [Child.spawn,ready.born.1] at spawn
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at spawn
  obtain ⟨_,_,_,rfl,_,_,rfl⟩ := spawn
  rw [← same] at enter
  exact ⟨same.symm,Option.some.inj (enter.symm.trans (Rounds.provisioned ready.branch).2)⟩

structure Delivered (p : Schema.Program) (s : Clock.Setup) (b : Raw.Budget)
    (d : Clock.Delivery) [Meaning] : Prop where
  observed : ∃ x f decl g body, Relay.Entry.Socket.descriptor s.launch = some x ∧
    Prefix p f g decl body b x 0 d.issued (provisionedChild b d) d.service ∧
    (27 ≤ b.steps → (d.issued.data.host.tape 0 (request x)).val.status ≤ 0 →
      ∃ t, Completion p body b x 0 (provisionedChild b d) d.service t)

theorem delivered [Meaning] (ok : inspect bs = some p)
    (ready : Clock.Prepared bs p a s b d) (room : 22 ≤ b.steps) (depth : 1 < b.depth) :
    Delivered p s b d := by
  obtain ⟨x,socket,pos,range,same⟩ := issuedRoot ready.issue b
  obtain ⟨_,f,decl,g,_,_,body,_,_,_,_,_,entry,point,sites,accepted⟩ := inspected ok
  obtain ⟨q,w,path⟩ := first entry point sites accepted pos range (Or.inl rfl) d.issued room depth
  obtain ⟨rfl,rfl⟩ := matched ready same path.transferred.raw path.transferred.call
  exact ⟨x,f,decl,g,body,socket,path,fun paid =>
    completes path point.worker sites accepted (Or.inl rfl) paid⟩

theorem scheduled [Meaning] (ok : inspect bs = some p)
    (sent : Clock.delivery bs a b = some (p,s,d))
    (room : 22 ≤ b.steps) (depth : 1 < b.depth) {n : Nat} (paid : 64 ≤ n) :
    let m := Clock.checkedMachine p (Constructor.Entry.recap a n) b
    Tasks.Reachable m (Tasks.initial (Constructor.Entry.recap a n).fid s.initial)
        (.running (d.both s)) ∧
      (∀ y, Tasks.Step m (.running (d.fork s)) y → Tasks.Step m y (.running (d.both s))) ∧
      Choices.Pair (d.both s) d.parent d.service ∧ (d.both s).cells = s.table.cells ∧
      Delivered p s b d := by
  have h := Clock.preparedDelivery sent
  obtain ⟨reach,pair,cells,_⟩ := h.running paid
  exact ⟨reach,fun _ => h.joined paid,pair,cells,delivered ok h room depth⟩

#print axioms matched
#print axioms delivered
#print axioms scheduled
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
