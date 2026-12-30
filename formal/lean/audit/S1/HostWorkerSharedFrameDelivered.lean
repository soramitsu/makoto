import HostWorkerSharedFrameProgram
import HostWorkerSharedDelivered

/-! Use the tape and captured arguments of the actual first offer.
    The two scheduling orders reach the same task pair. The parser
    and close continuations are local statements about that worker. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Constructor.Entry.Dispatch.Rules.Levels Coverage
variable {p : Schema.Program} {b : Raw.Budget} {bs : List UInt8}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {d : Clock.Delivery}

structure FirstRead (p : Schema.Program) (s : Clock.Setup) (b : Raw.Budget)
    (d : Clock.Delivery) [Meaning] : Prop where
  classified : ∃ x f decl g body, Relay.Entry.Socket.descriptor s.launch = some x ∧
    Prefix p f g decl body b x 0 d.issued (provisionedChild b d) d.service ∧
    if 0 < (d.issued.data.host.tape 0 (request x)).val.status then
      ∃ frame inner code t,
        Parsing p b x 0 (provisionedChild b d) d.service body frame inner code t
    else
      parse p b (provisionedChild b d) = none ∧
      (27 ≤ b.steps → ∃ t, Completion p body b x 0 (provisionedChild b d) d.service t)

theorem firstRead [Meaning] (ok : inspect bs = some p) (checked : frameChecked p = true)
    (issued : Clock.Prepared bs p a s b d) (steps : 22 ≤ b.steps) (depth : 1 < b.depth) :
    FirstRead p s b d := by
  obtain ⟨x,socket,pos,range,same⟩ := issuedRoot issued.issue b
  obtain ⟨_,f,decl,g,frame,_,body,_,_,inner,_,_,entry,point,sites,accepted⟩ := inspected ok
  obtain ⟨q,w,path⟩ := first entry point sites accepted pos range (Or.inl rfl) d.issued steps depth
  obtain ⟨rfl,rfl⟩ := matched issued same path.transferred.raw path.transferred.call
  refine ⟨x,f,decl,g,body,socket,path,?_⟩
  split
  · rename_i yes
    exact ⟨frame,inner,parses point path (handoff ok) checked steps depth yes⟩
  rename_i no
  refine ⟨?_,fun paid => completes path point.worker sites accepted (Or.inl rfl)
    paid (Int.le_of_not_gt no)⟩
  obtain ⟨t,ran⟩ := path.ran
  rw [if_neg (by rw [path.requested]; exact no)] at ran
  simp only [parse,ran.1,Option.bind_eq_bind,Option.bind_some]

theorem firstReadScheduled [Meaning] (ok : inspect bs = some p) (checked : frameChecked p = true)
    (sent : Clock.delivery bs a b = some (p,s,d))
    (steps : 22 ≤ b.steps) (depth : 1 < b.depth) {n : Nat} (paid : 64 ≤ n) :
    let m := Clock.checkedMachine p (Constructor.Entry.recap a n) b
    Tasks.Reachable m (Tasks.initial (Constructor.Entry.recap a n).fid s.initial)
        (.running (d.both s)) ∧
      (∀ v, Tasks.Step m (.running (d.fork s)) v → Tasks.Step m v (.running (d.both s))) ∧
      Choices.Pair (d.both s) d.parent d.service ∧ (d.both s).cells = s.table.cells ∧
      FirstRead p s b d := by
  have h := Clock.preparedDelivery sent
  obtain ⟨reach,pair,cells,_⟩ := h.running paid
  exact ⟨reach,fun _ => h.joined paid,pair,cells,firstRead ok checked h steps depth⟩

#print axioms firstRead
#print axioms firstReadScheduled
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
