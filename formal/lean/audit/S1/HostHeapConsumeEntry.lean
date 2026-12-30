import HostHeapConsumeCall

/-! Consume an option returned through a checked user call. The
    successful final inventory consists entirely of retired owners and
    unused stock. The successful history includes the transferred root
    and its source-level allocation receipt. -/
namespace Makoto.S1.HostReserve.Shared.Consume
open Schema Raw Full Raw.Full.SharedHeap
open Alias (blank)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
open Export (inputs original)

def enter (p : Schema.Program) (a : Interface) (q : VC.Input) (o : Heap.Oracle) :
    Outcome Window Scope Full.Value Full.Fault :=
  if q.budget.depth < 2 then .rejected .limit 0 0 else
  match p.fns[q.fid]?,Raw.beginAt machine p q.fid with
  | some f,some c =>
    match Calls.prepare p f q.args with
    | some s => drive machine (engine a o) p f q.budget q.fuel c (home (initial s q.next q.fuel))
    | none => .rejected .invalid 0 0
  | _,_ => .rejected .invalid 0 0

def entry (bs : List UInt8) (a : Interface) (q : VC.Input) (o : Heap.Oracle) :=
  match decodeAll bs with
  | some p => enter p a q o
  | none => .rejected .invalid 0 0

abbrev Answered := Answer Window Scope Full.Value

def Clean (q : VC.Input) (j : Job) (t : Scope) :=
  t.child = none ∧ t.mem.cells = [] ∧ t.mem.data.store.ids = [] ∧
    t.mem.data.next = q.next + j.count ∧
    (t.mem.data.store.retired ++ t.mem.data.stock).Perm (original q) ∧
    (t.mem.data.store.retired ++ t.mem.data.stock).Nodup

def Done (p : Schema.Program) (f : Func) (a : Interface) (j : Job)
    (q : VC.Input) (o : Heap.Oracle) (out : Answered) :=
  Full.Correct machine (engine a o) p f q.budget (start j q.fid)
    (home (initial (inputs f q.args) q.next q.fuel)) out ∧
  out.value = Full.unit ∧ out.state.ticks = ticks j o q.next ∧
  out.history.length = ticks j o q.next+1 ∧ (∀ s ∈ out.history, Good s.mem) ∧
  delivered p a o f j q.args q.next out.history out.memory ∧ Clean q j out.memory

def Safe (bs : List UInt8) (p : Schema.Program) (f : Func) (a : Interface) (j : Job)
    (q : VC.Input) (o : Heap.Oracle) : Prop :=
  match entry bs a q o with
  | .rejected why .. => why = .limit ∧ (q.budget.depth < 2 ∨
      q.budget.steps < ticks j o q.next ∨ q.fuel < ticks j o q.next+1)
  | .success out => Done p f a j q o out

variable {p : Schema.Program} {a : Interface} {f : Func} {j : Job} {o : Heap.Oracle}
    {bs : List UInt8} {q : VC.Input} {out : Answered}

theorem clean (correct : Full.Correct machine (engine a o) p f q.budget (start j q.fid)
    (home (initial (inputs f q.args) q.next q.fuel)) out)
    (value : out.value = Full.unit)
    (seen : delivered p a o f j q.args q.next out.history out.memory) :
    Clean q j out.memory := by
  obtain ⟨s,c,_,_,_,time,_,last⟩ := seen
  have fin := correct.2.2.2.1
  have perm := fin.2.2.1
  have apart := fin.2.2.2.1
  have gone : out.memory.mem.data.store.ids = [] := by
    simp [last,home,used,ended,blank,Store.ids,holesFree]
  have none : out.memory.mem.cells = [] := by rw [last];rfl
  have zero : (engine a o).held out.value = [] := by
    simp [value,engine,Full.unit,Value.owners,Kind.owns]
  have left : (engine a o).books out.memory =
      out.memory.mem.data.store.retired ++ out.memory.mem.data.stock := by
    rw [books]
    simp [State.books,Store.inventory,gone,none]
  have right : (engine a o).books (home (initial (inputs f q.args) q.next q.fuel)) =
      original q := by
    rw [books]
    simp [home,initial,State.books,BoxOracle.initial,Export.inventory,original]
  rw [zero,List.nil_append,left,right] at perm
  rw [zero,List.nil_append,left] at apart
  exact ⟨by rw [last];rfl,none,gone,by rw [last];exact time,perm,apart⟩

theorem sound (read : decodeAll bs = some p) (idx : p.fns[q.fid]? = some f)
    (test : check p a f = some j) (good : Static.Admissible p f q.args) (oracle : Heap.Oracle) :
    Safe bs p f a j q oracle := by
  have sel := checked test
  have first : beginAt machine p q.fid = some (start j q.fid) := by
    simp only [beginAt,idx,sel.code,Option.bind_eq_bind,Option.bind_some]
    rfl
  by_cases short : q.budget.depth < 2
  · simp [Safe,entry,read,enter,short]
  simp only [Safe,entry,read,enter,short,if_false,idx,first,prepared sel good]
  have result := execution (fid := q.fid) (o := oracle) (base := q.next) sel good q.fuel
    q.budget q.fuel (Nat.le_of_not_gt short) (Nat.zero_le _)
    (by simp [home,initial,BoxOracle.initial])
  cases ran : drive machine (engine a oracle) p f q.budget q.fuel (start j q.fid)
      (home (initial (inputs f q.args) q.next q.fuel)) with
  | rejected why site tick =>
    rw [ran] at result
    exact ⟨result.1,.inr result.2⟩
  | success out =>
    rw [ran] at result
    obtain ⟨correct,value,time,len,all,hit⟩ := result
    exact ⟨correct,value,time,len,all,hit,clean correct value hit⟩

#print axioms clean
#print axioms sound
end Makoto.S1.HostReserve.Shared.Consume
