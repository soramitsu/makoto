import HostGrantedLedger

/-! Give each issued worker two distinct projection slots. The scalar
    budget and schedule length do not determine this numbering. Each
    worker keeps its own two slots until it finishes, even when later
    workers finish first. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

def main (side : Bool) := if side then 17 else 12
def slot (side : Bool) (i : Nat) := (if side then 19 else 18) + 2*(i-2)
def cell (side : Bool) : SharedHeap.Cell := ⟨if side then 102 else 101,Raw.Full.unit⟩
def keys (side : Bool) (jobs : List Nat) := jobs.map (slot side) ++ [main side]
def row (side : Bool) : List Nat → SharedHeap.Entry
  | [] => .active (main side) [] (cell side)
  | i::is => .active (slot side i) (keys side is) (cell side)
def data (extra : Nat) : BoxOracle.State :=
  ⟨⟨List.replicate (18+2*extra) Raw.Full.empty,[],[]⟩,2,[]⟩
def ledger (extra : Nat) (jobs : List Nat) : SharedHeap.State :=
  ⟨data extra,[row true jobs,row false jobs]⟩

theorem roots (side : Bool) (jobs : List Nat) : (row side jobs).roots = keys side jobs := by
  cases jobs <;> rfl

theorem refs (side : Bool) (jobs : List Nat) :
    (row side jobs).refs = List.replicate (jobs.length+1) (cell side).id := by
  cases jobs <;> simp [row,SharedHeap.Entry.refs,keys]

theorem disjoint (jobs : List Nat) (i : Nat) : slot false i ∉ keys true jobs := by
  simp only [keys,List.mem_append,List.mem_map,List.mem_singleton,slot,main]
  intro h
  rcases h with ⟨j,_,eq⟩ | eq <;> simp at eq <;> omega

theorem other (jobs : List Nat) (i : Nat) : slot true i ∉ keys false jobs := by
  simp only [keys,List.mem_append,List.mem_map,List.mem_singleton,slot,main]
  intro h
  rcases h with ⟨j,_,eq⟩ | eq <;> simp at eq <;> omega

def Issued (jobs : List Nat) := ∀ i ∈ jobs, 2 ≤ i

theorem reserved (issued : Issued jobs) (low : 2 ≤ i) :
    slot side i ∈ keys side jobs ↔ i ∈ jobs := by
  simp only [keys,List.mem_append,List.mem_map,List.mem_singleton]
  constructor
  · rintro (⟨j,inside,eq⟩|eq)
    · have := issued j inside
      have same : j = i := by unfold slot at eq; omega
      exact same ▸ inside
    cases side <;> simp [slot,main] at eq <;> omega
  exact fun hit => .inl ⟨i,hit,rfl⟩

theorem erased (issued : Issued jobs) (hit : i ∈ jobs) :
    (keys side jobs).erase (slot side i) = keys side (jobs.erase i) := by
  induction jobs with
  | nil => contradiction
  | cons j js ih =>
    by_cases eq : j = i
    · subst j; simp [keys]
    have low := issued j (.head _)
    have live := issued i hit
    have other : slot side j ≠ slot side i := by unfold slot; omega
    have drop := ih (fun _ h => issued _ (List.mem_cons_of_mem _ h))
      ((List.mem_cons.mp hit).resolve_left (Ne.symm eq))
    simp only [keys] at drop
    simp [keys,eq,other,drop]

#print axioms roots
#print axioms refs
#print axioms disjoint
#print axioms other
#print axioms reserved
#print axioms erased
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
