import HostFlowDynamicSharedTable

/-! The original byte entry reads the function with its original
    requires and ensures. The same full ownership interpreter runs it.
    A successful reply supplies the receipt used in the logical proof. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.SharedAudit
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open HostReserve.Shared
open Raw.Full.SharedHeap (Interface Cell)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
open Alias (point)

variable {bs : List UInt8} {p : Schema.Program} {a : Interface} {f : Func}
    {q : HostReserve.VC.Input} {code : Block} {u : Export.Pending} {count : Nat}
    {gs : List Obligation} {o : Heap.Oracle}

theorem execution (read : decodeAll bs = some p) (idx : p.fns[q.fid]? = some f)
    (fn : f.body = some code) (h : Export.Header p f a)
    (scanOk : Export.scan p f a (Export.start f) code = some (u,count))
    (good : Static.Admissible p f q.args) (oracle : Heap.Oracle) :
    Export.Safe bs p f a q oracle code u count := by
  have first : beginAt machine p q.fid = some (point q.fid (machine.start code) [] 0) := by
    simp only [beginAt,idx,fn,Option.bind_eq_bind,Option.bind_some]
    rfl
  by_cases short : q.budget.depth = 0
  · simp [Export.Safe,Export.entry,read,Export.enter,short]
  simp only [Export.Safe,Export.entry,read,Export.enter,short,if_false,idx,first,Export.prepared h good]
  have result := Export.execute (o := oracle) (tick := 0) (fid := q.fid) h good
    (Export.ready h good q.next q.fuel) (machine.init code) scanOk q.budget q.fuel
    (by simp [HostReserve.Shared.initial,BoxOracle.initial])
  cases ran : drive machine (Export.engine a oracle) p f q.budget q.fuel
      (point q.fid (machine.start code) [] 0)
      (HostReserve.Shared.initial (Export.inputs f q.args) q.next q.fuel) with
  | rejected why site tick =>
    rw [ran] at result
    exact ⟨result.1,.inr (by simpa only [point,Nat.zero_add] using result.2)⟩
  | success out =>
    rw [ran] at result
    exact ⟨result.1,by simpa only [point,Nat.zero_add] using result.2⟩

variable [Meaning]

def Proven (bs : List UInt8) (p : Schema.Program) (f : Func) (a : Interface)
    (q : HostReserve.VC.Input) (o : Heap.Oracle) (code : Block) (u : Export.Pending) (count : Nat) :=
  Export.Safe bs p f a q o code u count ∧
    ∀ out, Export.entry bs a q o = .success out →
      Export.Partition q out ∧ Promises p f q.args out.memory.data.store (visible out.value)

theorem proven (read : decodeAll bs = some p) (idx : p.fns[q.fid]? = some f)
    (fn : f.body = some code) (h : Export.Header p f a)
    (scanned : Export.scan p f a (Export.start f) code = some (u,count))
    (ok : questions p a f u = some gs) (goals : ∀ g ∈ gs, g.Valid p)
    (typed : Static.Admissible p f q.args) (pre : Requires p f q.args) (oracle : Heap.Oracle) :
    Proven bs p f a q oracle code u count := by
  have safe := execution read idx fn h scanned typed oracle
  refine ⟨safe,?_⟩
  intro out ran
  unfold Export.Safe at safe
  rw [ran] at safe
  obtain ⟨correct,_,_,post⟩ := safe
  have fin := correct.2.2.2.1
  have perm := fin.2.2.1
  have unique := fin.2.2.2.1
  rw [Export.books,Export.books] at perm
  rw [Export.books] at unique
  refine ⟨⟨?_,unique,?_⟩,source ok goals typed pre post.2.2.2.2.1 _⟩
  · simpa only [Export.engine,SharedHeap.State.books,HostReserve.Shared.initial,BoxOracle.initial,
      Export.inventory,List.flatMap_nil,List.append_nil,Export.original] using perm
  simp [SharedHeap.State.books,post.2.2.2.1,Store.inventory,post.2.2.1]

theorem success (safe : Proven bs p f a q o code u count)
    (depth : 0 < q.budget.depth) (time : code.length ≤ q.budget.steps) (room : code.length ≤ q.fuel) :
    ∃ out, Export.entry bs a q o = .success out ∧
      Export.Final p f a o q.args q.next u count out ∧ Export.Partition q out ∧
      Promises p f q.args out.memory.data.store (visible out.value) := by
  have run := safe.1
  unfold Export.Safe at run
  cases done : Export.entry bs a q o with
  | rejected why site tick =>
    rw [done] at run
    rcases run.2 with h|h|h <;> omega
  | success out =>
    rw [done] at run
    exact ⟨out,rfl,run.2.2.2,safe.2 _ done⟩

#print axioms execution
#print axioms proven
#print axioms success
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.SharedAudit
