import HostGrantedFamilySlots

/-! Derive the exact next shared heap, using the existing semantic
    operations. Releasing a worker can never retire a parent root. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}
variable {others : List Nat}

def rotate (extra : Nat) (side : Bool) (jobs others : List Nat) : SharedHeap.State :=
  ⟨data extra,[row (!side) others,row side jobs]⟩

theorem find (here : h ∈ keys side jobs) (away : h ∉ keys (!side) others) :
    SharedHeap.pick h (rotate extra side jobs others).cells =
      some (row side jobs,[row (!side) others]) := by
  simp [rotate,SharedHeap.pick,roots,here,away]

theorem split (side : Bool) (jobs : List Nat) :
    ∃ x xs, row side jobs = .active x xs (cell side) ∧ keys side jobs = x :: xs := by
  cases jobs <;> exact ⟨_,_,rfl,rfl⟩

theorem clone (issued : Issued jobs) (low : 2 ≤ i) (unused : i ∉ jobs) (fits : i < extra+2) :
    SharedHeap.alias o (rotate extra side jobs others) (main side) (slot side i) =
      some (rotate extra (!side) others (i::jobs)) := by
  have absent : slot side i ∉ keys side jobs := mt (reserved issued low).mp unused
  have elsewhere : slot side i ∉ keys (!side) others := by
    cases side
    · exact disjoint _ _
    exact other _ _
  have base : main side ∉ keys (!side) others := by
    cases side <;> simp [keys,main,slot] <;> intros <;> omega
  have hit := find (extra := extra) (jobs := jobs) (by simp [keys]) base
  have room : slot side i < 18+2*extra := by
    cases side <;> simp [slot] <;> omega
  have free : SharedHeap.free (rotate extra side jobs others) (slot side i) = true := by
    simp [SharedHeap.free,rotate,SharedHeap.State.roots,roots,elsewhere,absent,data,room,Raw.Full.empty,Value.kind,Value.children]
  obtain ⟨x,xs,eq,list⟩ := split side jobs
  rw [eq] at hit
  simp [SharedHeap.alias,free,hit,Heap.run,guard]
  simp [rotate,row,list]

theorem drop (issued : Issued jobs) (hit : i ∈ jobs) :
    SharedHeap.drop (rotate extra side jobs others) (slot side i) =
      some (rotate extra (!side) others (jobs.erase i)) := by
  have elsewhere : slot side i ∉ keys (!side) others := by
    cases side
    · exact disjoint _ _
    exact other _ _
  have found := find (extra := extra) ((reserved issued (issued _ hit)).mpr hit) elsewhere
  obtain ⟨x,xs,eq,old⟩ := split side jobs
  obtain ⟨y,ys,after,new⟩ := split side (jobs.erase i)
  have change := erased (side := side) issued hit
  rw [old,new] at change
  rw [eq] at found
  simp [SharedHeap.drop,found,SharedHeap.remove,SharedHeap.rest,change]
  simp [rotate,after]

theorem acquire (issued : Issued jobs) (low : 2 ≤ i) (unused : i ∉ jobs) (fits : i < extra+2) :
    Sweep.applyAll o (ledger extra jobs) (aliases i) = some (ledger extra (i::jobs)) := by
  have a := clone (side := false) (others := jobs) (o := o) issued low unused fits
  have b := clone (side := true) (others := i::jobs) (o := o) issued low unused fits
  change (SharedHeap.alias o (rotate extra false jobs jobs) (main false) (slot false i)).bind
    (fun r => Sweep.applyAll o r [.clone (main true) (slot true i)]) = _
  rw [a,Option.bind_some]
  exact (show (SharedHeap.alias o (rotate extra true jobs (i::jobs)) (main true) (slot true i)).bind
    (fun r => some r) = _ by rw [b]; rfl)

theorem release (issued : Issued jobs) (hit : i ∈ jobs) :
    Sweep.applyAll o (ledger extra jobs) (relinquish i) = some (ledger extra (jobs.erase i)) := by
  have a := drop (side := false) (others := jobs) (extra := extra) issued hit
  have b := drop (side := true) (others := jobs.erase i) (extra := extra) issued hit
  change (SharedHeap.drop (rotate extra false jobs jobs) (slot false i)).bind
    (fun r => Sweep.applyAll o r [.drop (slot true i)]) = _
  rw [a,Option.bind_some]
  exact (show (SharedHeap.drop (rotate extra true jobs (jobs.erase i)) (slot true i)).bind
    (fun r => some r) = _ by rw [b];rfl)

#print axioms find
#print axioms split
#print axioms clone
#print axioms drop
#print axioms acquire
#print axioms release
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
