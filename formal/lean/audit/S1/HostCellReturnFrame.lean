import HostCellReturnPath

/-! Split the address-free option conversion exactly at the original
    step boundary. On refusal only the empty error record exists at that
    point. On grant the Result still owns the task, and the detach has
    not been called. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Post
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

def source : HostSpawn.Snapshot :=
  ⟨fixed,{cells := [cells.mu,cells.atom]}⟩

def issuedTo (j : Task) := HostSpawn.reply source (EchoSpawn.request source (cells.args 1 0)) j

def working (q : Start) (j : Task) : HostSpawn.Snapshot :=
  ⟨q.aux,SharedCells.resume source.grants 14 j⟩

def atLimit : Task → HostSpawn.Snapshot
  | none => EchoDetach.failure source
  | some i => ⟨setSlot fixed 37 (some (.variant 4 0 [.task i])),SharedCells.resume source.grants 14 (some i)⟩

def released (j : Task) := if j.isSome then source else EchoDetach.failure source

def firstFrame (q : HostSpawn.Snapshot) : Option HostSpawn.Snapshot := do
  let (v,t) ← Makoto.S1.operand q.slots (.move 35)
  let success := Switch.Pattern.bind 1 [some 36]
  let slots ← if Switch.acceptsPattern success v then do
      let u ← Switch.install (.move 35) success v t
      (execute ⟨10,56⟩ u (.bind 37 (.variant 4 0 [.move 36]))).toOption
    else do
      guard (Switch.acceptsPattern .none v)
      let u ← Switch.install (.move 35) .none v t
      (execute ⟨10,57⟩ u (.bind 38 (.record 3 []))).toOption
  return {q with slots}

def secondFrame (q : HostSpawn.Snapshot) : Option (Task × HostSpawn.Snapshot) := do
  let s ← if (q.slots 37).isSome then some q.slots else
    (execute ⟨10,58⟩ q.slots (.bind 37 (.variant 4 1 [.copy 38]))).toOption
  let (v,t) ← Makoto.S1.operand s (.move 37)
  let success := Switch.Pattern.bind 0 [some 39]
  if Switch.acceptsPattern success v then
    let u ← Switch.install (.move 37) success v t
    let (workerId,dest) ← HostDetach.consume {q with slots := u} 39
    return (some workerId,dest)
  else
    let failed := Switch.Pattern.bind 1 [none]
    guard (Switch.acceptsPattern failed v)
    let u ← Switch.install (.move 37) failed v t
    return (none,{q with slots := u})

def suspended (z : Start) (j : Task) (stop : Config) : Start := ⟨stop,z.data,(atLimit j).slots⟩
def continued (z : Start) (j : Task) (final : Config) : Start := ⟨final,z.data,(released j).slots⟩

def room (z : Start) : Bool :=
  [36,37,38,39].all (hole z)

variable {p : Schema.Program} {z : Start} {j : Task} {i : Tasks.TaskId}

private theorem clear {s : Makoto.S1.Frame} {index : Nat} (x : Makoto.S1.Value)
    (free : s index = none) : setSlot (setSlot s index (some x)) index none = s := by
  funext l
  by_cases eq : l = index <;> simp [setSlot,eq,free]

theorem splitAtLimit (j : Task) :
    firstFrame (issuedTo j) = some (atLimit j) ∧
    secondFrame (atLimit j) = some (j,released j) := by
  cases j with
  | none =>
    constructor
    · change some (HostSpawn.Snapshot.mk (setSlot (setSlot
        (setSlot fixed 35 (some (.optional none))) 35 none) 38 (some (.record 3 []))) source.grants) = _
      rw [clear _ (show fixed 35 = none from rfl)]
      rfl
    · let s := (atLimit none).slots
      change some (none,HostSpawn.Snapshot.mk
        (setSlot (setSlot s 37 (some (.variant 4 1 [.record 3 []]))) 37 none) source.grants) = _
      rw [clear _ (show s 37 = none from rfl)]
      rfl
  | some j =>
    constructor
    · change some (HostSpawn.Snapshot.mk (setSlot (setSlot (setSlot (setSlot
        (setSlot fixed 35 (some (.optional (some (.task j))))) 35 none)
        36 (some (.task j))) 36 none) 37 (some (.variant 4 0 [.task j])))
        (atLimit (some j)).grants) = _
      rw [clear _ (show fixed 35 = none from rfl),clear _ (show fixed 36 = none from rfl)]
      rfl
    · let u := setSlot (setSlot (atLimit (some j)).slots 37 none) 39 (some (.task j))
      have consumed : HostDetach.consume ⟨u,(atLimit (some j)).grants⟩ 39 = some (j,source) := by
        change (if (j == j || false) then some (j,HostSpawn.Snapshot.mk (setSlot u 39 none)
          (HostDetach.remove (atLimit (some j)).grants j)) else none) = _
        have same : setSlot u 39 none = fixed := by
          unfold u
          change setSlot (setSlot (setSlot (setSlot fixed 37
            (some (.variant 4 0 [.task j]))) 37 none) 39 (some (.task j))) 39 none = _
          rw [clear _ (show fixed 37 = none from rfl),clear _ (show fixed 39 = none from rfl)]
        simp [same,HostDetach.remove,atLimit,SharedCells.resume,source]
      change (HostDetach.consume ⟨u,(atLimit (some j)).grants⟩ 39).bind
        (fun (i,t) => some (some i,t)) = _
      rw [consumed]
      rfl

theorem routed (ok : EchoDetach.check p = true) (j : Task) :
    EchoDetach.run p (issuedTo j) = some (j,released j) := by
  refine EchoDetach.routed ok ⟨rfl,rfl,rfl,rfl,.inl rfl⟩ _ _ ?_
  intro i _ tag held
  rcases held with ⟨h,_,eq⟩ | ⟨w,mem,_⟩
  · cases eq
  · cases mem

theorem keepsRight (i : Tasks.TaskId) :
    (atLimit (some i)).slots 37 = some (.variant 4 0 [.task i]) ∧
    HostSpawn.permits (atLimit (some i)) (.worker i 14) ∧
    ∀ tag, ¬ HostSpawn.permits (released (some i)) (.worker i tag) := by
  refine ⟨rfl,.inr ⟨(i,14),by simp [atLimit,SharedCells.resume],rfl⟩,?_⟩
  intro tag held
  rcases held with ⟨h,_,eq⟩ | ⟨w,mem,_⟩
  · cases eq
  · cases mem

theorem returnRights (j : Task) :
    (released j).slots 35 = none ∧ (released j).slots 36 = none ∧
      (released j).slots 37 = none ∧ (released j).slots 39 = none ∧
      (released j).slots 38 = (if j.isSome then none else some (.record 3 [])) ∧
      (released j).grants = source.grants := by
  cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem disjoint (available : room z = true) (old : Separate (back z j))
    (issued : (back z j).aux = (issuedTo j).slots) (stop final : Config) :
    Separate (suspended z j stop) ∧ Separate (continued z j final) := by
  have left : (store z).locals[37]? = some Raw.Full.empty :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp available 37 (by simp))).1
  have right : (store z).locals[38]? = some Raw.Full.empty :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp available 38 (by simp))).1
  have base (l : Nat) (live : (fixed l).isSome = true) :
      (store z).locals[l]? = some Raw.Full.empty := by
    apply old l
    rw [issued]
    by_cases eq : l = 35
    · subst l; rfl
    · simpa [issuedTo,source,HostSpawn.reply,EchoSpawn.request,setSlot,eq] using live
  constructor
  · intro l live
    by_cases a : l = 37
    · subst l; exact left
    by_cases b : l = 38
    · subst l; exact right
    apply base l
    cases j <;> simpa [suspended,atLimit,EchoDetach.failure,source,setSlot,a,b] using live
  · intro l live
    by_cases b : l = 38
    · subst l; exact right
    apply base l
    cases j <;> simpa [continued,released,EchoDetach.failure,source,setSlot,b] using live

#print axioms splitAtLimit
#print axioms routed
#print axioms disjoint
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Post
