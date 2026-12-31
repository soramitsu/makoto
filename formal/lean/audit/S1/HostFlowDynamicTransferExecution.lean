import HostFlowDynamicTransferTable
import HostHeapConsumePackage

/-! Follow the actual call stack, including the state that installs
    the child's result in the consumer. Every transferred owner occurs
    exactly once in the final retirement list and never in the stock. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.TransferAudit
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open HostReserve.Shared
open Raw.Full.SharedHeap (Interface Cell)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

open Consume (Job Answered)
open Raw.Full.SharedHeap (Good)
variable {p : Schema.Program} {a : Interface} {f : Func} {j : Job}
    {q : HostReserve.VC.Input} {o : Heap.Oracle} {bs : List UInt8} {out : Answered}

theorem execution (read : decodeAll bs = some p) (idx : p.fns[q.fid]? = some f)
    (sel : Consume.Checked p a f j) (good : Static.Admissible p f q.args) (oracle : Heap.Oracle) :
    Consume.Safe bs p f a j q oracle := by
  have first : beginAt machine p q.fid = some (Consume.start j q.fid) := by
    simp only [beginAt,idx,sel.code,Option.bind_eq_bind,Option.bind_some]
    rfl
  by_cases short : q.budget.depth < 2
  · simp [Consume.Safe,Consume.entry,read,Consume.enter,short]
  simp only [Consume.Safe,Consume.entry,read,Consume.enter,short,if_false,idx,first,
    Consume.prepared sel good]
  have result := Consume.execution (fid := q.fid) (o := oracle) (base := q.next) sel good q.fuel
    q.budget q.fuel (Nat.le_of_not_gt short) (Nat.zero_le _)
    (by simp [Consume.home,HostReserve.Shared.initial,BoxOracle.initial])
  cases ran : drive machine (Consume.engine a oracle) p f q.budget q.fuel (Consume.start j q.fid)
      (Consume.home (HostReserve.Shared.initial (Export.inputs f q.args) q.next q.fuel)) with
  | rejected why site tick =>
    rw [ran] at result
    exact ⟨result.1,.inr result.2⟩
  | success out =>
    rw [ran] at result
    obtain ⟨correct,value,time,len,all,hit⟩ := result
    exact ⟨correct,value,time,len,all,hit,Consume.clean correct value hit⟩

def Retired (c : Option Cell) (last : Consume.Scope) :=
  ∀ id ∈ Export.owners c, last.mem.data.store.retired.count id = 1 ∧
    id ∉ last.mem.data.stock

theorem once {s : SharedHeap.State} {c : Option Cell} {last : Consume.Scope}
    (clean : Consume.Clean q j last) (done : last = Consume.home (Consume.used f s c)) :
    Retired c last := by
  intro id owner
  have seen : id ∈ last.mem.data.store.retired := by
    rw [done]
    exact List.mem_append_left s.data.store.retired owner
  obtain ⟨nodup,_,unique⟩ := List.nodup_append.mp clean.2.2.2.2.2
  exact ⟨nodup.count.trans (if_pos seen),fun hit => unique id seen id hit rfl⟩

/-- For the same inputs and draw the logical result agrees with an
    isolated call. Identity remains in the concrete allocation receipt. -/
theorem samePayload {args : List Full.Value} {base : Nat}
    {u : Export.Pending} {c d : Option Cell}
    (x : Export.Issued p a o args base u c) (y : Export.Issued p a o args base u d) :
    SharedAudit.visible c = SharedAudit.visible d := by
  obtain ⟨_,atLeft,_,_,left,_⟩ := x
  obtain ⟨_,atRight,_,_,right,_⟩ := y
  cases Option.some.inj (atLeft.symm.trans atRight)
  have same := left.trans right.symm
  cases c <;> cases d <;> simp [SharedAudit.visible] at same ⊢
  exact same

def childInput (q : HostReserve.VC.Input) (j : Job) : HostReserve.VC.Input :=
  {q with fid := j.caller.callee}

def Handoff [Meaning] (bs : List UInt8) (p : Schema.Program) (a : Interface)
    (f : Func) (j : Job) (q : HostReserve.VC.Input) (o : Heap.Oracle) (out : Answered) :=
  Consume.Clean q j out.memory ∧ Promises p f q.args out.memory.mem.data.store out.value ∧
  ∃ s c, Consume.home (Consume.installed f j.caller.dst s c) ∈ out.history ∧
    Good (Consume.installed f j.caller.dst s c) ∧
    Export.Issued p a o q.args q.next j.output c ∧ c.isSome = o (q.next+j.output.draw) ∧
    Promises p j.fn q.args (Export.released s).data.store (SharedAudit.visible c) ∧
    Retired c out.memory ∧
    ∀ isolated, Export.entry bs a (childInput q j) o = .success isolated →
      SharedAudit.visible c = SharedAudit.visible isolated.value

def Proven [Meaning] (bs : List UInt8) (p : Schema.Program) (a : Interface)
    (f : Func) (j : Job) (q : HostReserve.VC.Input) (o : Heap.Oracle) :=
  Requires p j.fn q.args ∧
  SharedAudit.Proven bs p j.fn a (childInput q j) o j.body j.output j.count ∧
  Consume.Safe bs p f a j q o ∧ ∀ out, Consume.entry bs a q o = .success out →
    Handoff bs p a f j q o out

#print axioms execution
#print axioms once
#print axioms samePayload
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.TransferAudit
