import HostGrantedFamilyCounts

/-! A finite predicate on the current scheduler state. No projected
    heap is consulted. A history from an initial scheduler table
    provides the finite-index property for free. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

def person : Slot → Bool
  | some (.live 14 _) | some (.done 14 _) => true
  | _ => false

def leader : Slot → Bool
  | some (.live 10 _) => true
  | _ => false

def scan (r : Mutex.Table) :=
  decide (2 ≤ r.tasks.next) && (r.tasks.read 0).isNone && leader (r.tasks.read 1) &&
  (List.range r.tasks.next).all (fun i => i < 2 || person (r.tasks.read i)) &&
  Denial.cursor r == 2 && !waiting r && holds r

theorem checked (finite : r.tasks.Valid (fun _ _ => True)) (accepted : scan r = true) :
    Frames r := by
  simp only [scan,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none,List.all_eq_true,
    List.mem_range,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at accepted
  obtain ⟨⟨⟨⟨⟨⟨size,zero⟩,head⟩,jobs⟩,cursor⟩,ready⟩,owner⟩ := accepted
  refine ⟨⟨size,zero,?_,?_,?_⟩,cursor,ready,owner⟩
  · simp only [leader] at head
    split at head <;> first | contradiction | exact ⟨_,by assumption⟩
  · intro i low lt
    have ok := (jobs i lt).resolve_left (by omega)
    simp only [person] at ok
    split at ok
    · exact .inl ⟨_,by assumption⟩
    · exact .inr ⟨_,by assumption⟩
    contradiction
  intro i hi
  cases eq : r.tasks.read i with
  | none => rfl
  | some task => exact (Nat.not_lt.mpr hi (finite.2 _ _ eq).1.2).elim

theorem base (extra : Nat) : SharedHeap.Good (ledger extra []) := by
  have blank (k : Nat) : (List.replicate k Raw.Full.empty).flatMap Value.owners = [] := by
    induction k with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.flatMap_cons,ih]
      simp [Raw.Full.empty,Value.owners,Kind.owns]
  refine ⟨?_,?_,?_⟩
  · simp [ledger,data,cell,row,SharedHeap.State.books,Store.inventory,Store.ids,
      SharedHeap.Entry.ids,SharedHeap.Cell.ids,blank,Value.owners,Raw.Full.unit,Kind.owns]
  · simp [ledger,SharedHeap.State.roots,roots,keys,main]
  intro i hit
  simp [ledger,SharedHeap.State.roots,roots,keys,main] at hit
  have room : i < 18+2*extra := by omega
  simp [SharedHeap.Vacant,ledger,data,room]

#print axioms checked
#print axioms base
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
