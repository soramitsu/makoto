import HostFlowDynamicTransferExecution

/-! The producer's own obligations apply at the handoff because the
    generated call-site obligations establish its original preconditions.
    There is no assumption about which allocations will succeed. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.TransferAudit
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open HostReserve.Shared
open Raw.Full.SharedHeap (Interface Cell)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

open Consume (Job)
variable [Meaning] {p : Schema.Program} {a : Interface} {t : Packet} {f : Func}
    {j : Job} {q : HostReserve.VC.Input} {o : Heap.Oracle} {bs : List UInt8}
    {ds gs : List Obligation}

theorem proven (read : decodeAll bs = some p) (gen : generate p a = some t)
    (valid : ∀ row ∈ t.functions, ∀ g ∈ row.2, g.Valid p)
    (idx : p.fns[q.fid]? = some f) (call : Consume.Checked p a f j)
    (ask : demands p f j = some ds) (post : HeapAudit.questions p f = some gs)
    (row : (q.fid,ds ++ gs) ∈ t.functions) (typed : Static.Admissible p f q.args)
    (req : Requires p f q.args) (oracle : Heap.Oracle) :
    Proven bs p a f j q oracle := by
  obtain ⟨hs,callee,questions⟩ := child gen call
  have all := valid _ row
  have needs := forwarded call ask (fun g mem => all g (List.mem_append_left _ mem)) typed req
  have args := Consume.delegated call typed
  have alone := SharedAudit.proven (q := childInput q j) read call.slot call.found call.header
    call.scanned questions (valid _ callee) args needs oracle
  have safe := execution read idx call typed oracle
  refine ⟨needs,alone,safe,?_⟩
  intro out hit
  unfold Consume.Safe at safe
  rw [hit] at safe
  obtain ⟨_,value,_,_,good,delivery,clean⟩ := safe
  obtain ⟨s,c,installed,issued,_,_,_,last⟩ := delivery
  have returned : Static.Has p false f.ret out.value := by
    rw [call.ret,value]
    exact .unit
  have promises := HeapAudit.entails post (fun g mem => all g (List.mem_append_right _ mem))
    typed req returned out.memory.mem.data.store
  refine ⟨clean,promises,s,c,installed,good _ installed,issued,Consume.grant issued,
    SharedAudit.source questions (valid _ callee) args needs issued _,
    once clean last,?_⟩
  intro isolated ran
  have proof := alone.1
  unfold Export.Safe at proof
  rw [ran] at proof
  obtain ⟨_,_,_,final⟩ := proof
  exact samePayload issued final.2.2.2.2.1

/-- For the branch determined by the actual allocation oracle,
    meeting the computed budget proves both concrete returns. -/
theorem success (safe : Proven bs p a f j q o)
    (deep : 2 ≤ q.budget.depth) (time : Consume.ticks j o q.next ≤ q.budget.steps)
    (room : Consume.ticks j o q.next + 1 ≤ q.fuel) :
    ∃ out isolated, Consume.entry bs a q o = .success out ∧
      Export.entry bs a (childInput q j) o = .success isolated ∧
      Consume.Done p f a j q o out ∧ Handoff bs p a f j q o out ∧
      Export.Partition (childInput q j) isolated ∧
      Promises p j.fn q.args isolated.memory.data.store (SharedAudit.visible isolated.value) := by
  have run := safe.2.2.1
  unfold Consume.Safe at run
  cases done : Consume.entry bs a q o with
  | rejected why site tick =>
    rw [done] at run
    rcases run.2 with h|h|h <;> omega
  | success out =>
    rw [done] at run
    unfold Consume.ticks at time room
    obtain ⟨isolated,ran,_,parts,post⟩ := SharedAudit.success safe.2.1
      (by change 0 < q.budget.depth; omega)
      (by change j.body.length ≤ q.budget.steps; omega)
      (by change j.body.length ≤ q.fuel; omega)
    exact ⟨out,isolated,rfl,ran,run,safe.2.2.2 out done,parts,post⟩

#print axioms proven
#print axioms success
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.TransferAudit
