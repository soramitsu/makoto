import EchoParentRun
import EchoStartHandoff

/-! Project the worker handoff out of the same accepted socket,
    parent wake identifier and shared cells used in setup. The parent
    owns both cells and no undetached worker at this boundary. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoParent
open Schema Raw Raw.Full Raw.Full.Goal
open EchoReceive (put putOther copy numberLive bitLive)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {m : Calls.State} {s t : Store}
    {obs : Machine.Obs} {w : Effects.World} {rs : Machine.Tape obs} {v : Full.Value}
    {i j : Nat} {x y : Int}

structure Cells where
  mutexId : Nat
  counterId : Nat
  counterTag : Nat
  legal : 0 < mutexId ∧ 0 < counterId ∧ mutexId ≠ counterId

def Cells.mu (c : Cells) := EchoShared.mutexHandle c.mutexId
def Cells.atom (c : Cells) := EchoShared.counter c.counterId c.counterTag
def Cells.args (c : Cells) (socket task : Int) : EchoSpawn.Args :=
  ⟨c.mutexId,c.counterId,c.counterTag,socket,task⟩

def Cells.parent (c : Cells) (socket task : Int) : HostSpawn.Snapshot :=
  let installed := EchoShared.install (fun _ => none) c.mu c.atom
  let s := setSlot installed 21 (some (S1.Value.num .u64 task))
  ⟨setSlot s 27 (some (S1.Value.num .i64 socket)),{cells := [c.mu,c.atom]}⟩

def Cells.worker (c : Cells) (socket task : Int) : HostSpawn.Snapshot :=
  ⟨EchoShared.child c.mu c.atom socket task,{cells := [c.mu,c.atom]}⟩

variable {c : Cells} {socket task : Int} {cap : Nat} {sch : Sync.Scheduler}

theorem tagFits (cap : Nat) (sch : Sync.Scheduler) : Data.inRange .U64 (tag cap sch) = true := by
  rw [Full.rangeEq]
  change 0 ≤ tag cap sch ∧ tag cap sch < 2^64
  have := sch.id.isLt
  unfold tag
  split <;> omega

theorem signedSocket (ok : Data.inRange .I64 socket = true) : S1.Ty.i64.Fits socket := by
  have h := (Full.rangeEq ..).mp ok
  change -(2:Int)^64 ≤ 2 * socket ∧ 2 * socket < (2:Int)^64 at h
  change -9223372036854775808 ≤ socket ∧ socket ≤ 9223372036854775807
  omega

theorem parentReady (shared : EchoShared.check p = true) (c : Cells)
    (conn : Data.inRange .I64 socket = true) (wake : Data.inRange .U64 task = true) :
    EchoTransfer.Ready p (c.parent socket task) (c.args socket task) := by
  have fit : S1.Ty.u64.Fits task := by
    have h := (Full.rangeEq ..).mp wake
    change 0 ≤ task ∧ task < 2^64 at h
    change 0 ≤ task ∧ task ≤ 18446744073709551615
    omega
  refine ⟨EchoSpawn.checked.mpr ⟨shared,⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl,c.legal,
    ⟨signedSocket conn,fit⟩,HostSpawn.accepted.mpr ⟨rfl,?_⟩⟩,rfl,rfl,rfl,rfl,.inl rfl⟩
  exact List.Subset.refl _

theorem fresh (c : Cells) (socket task : Int) (i : Tasks.TaskId) :
    EchoDetach.FreshId (c.parent socket task) i := by
  intro j
  simp [HostSpawn.permits,SharedCells.rights,Cells.parent,SharedCells.Handle.ticket]

structure Fork (p : Schema.Program) (c : Cells) (socket task : Int) (up : Store) : Prop where
  conn : up.locals[27]? = some (number socket .I64)
  parent : up.locals[21]? = some (number task .U64)
  nonnegative : 0 ≤ socket
  signed : Data.inRange .I64 socket = true
  unsigned : Data.inRange .U64 task = true
  ready : EchoTransfer.Ready p (c.parent socket task) (c.args socket task)

theorem Fork.operands (h : Fork p c socket task s) (o : Heap.Oracle) (n : Nat) :
    EchoSpawn.read (c.parent socket task) c.counterTag = some (c.args socket task) ∧
    EchoShared.run o c.mu c.atom EchoShared.launch n (EchoShared.parent c.mu c.atom) =
      some (n,.worker 14 35 (EchoShared.parent c.mu c.atom) (EchoShared.worker c.mu c.atom)) ∧
    EchoShared.cloneArgs (c.parent socket task).slots o n =
      some (n,EchoShared.values c.mu c.atom socket task,(c.parent socket task).slots) ∧
    ∃ body, EchoSpawn.Located p body ∧
      ∀ k saved (b : Raw.Budget) (ticks : Nat), ticks < b.steps → ∀ switches : Bool,
        Raw.step machine p b {switches} (EchoSpawn.caller body k saved 14 ticks) =
          ⟨if switches then .yield else .next,if switches then .switched else .running,
           EchoSpawn.caller body k saved 15 (ticks+1)⟩ := by
  obtain ⟨_,send,copy,_⟩ := EchoSpawn.window h.ready.1 o n
  obtain ⟨body,site⟩ := EchoSpawn.located h.ready.1
  exact ⟨rfl,send,copy,body,site,EchoSpawn.callerStep site⟩

theorem Fork.detach (h : Fork p c socket task s) (ok : EchoTransfer.check p = true)
    (o : Heap.Oracle) (n : Nat) :
    EchoTransfer.launch p o n c.counterTag (c.parent socket task) ⟨socket,none⟩ =
      some (EchoDetach.failure (c.parent socket task),none) ∧
    ∀ i, EchoTransfer.launch p o n c.counterTag (c.parent socket task) ⟨socket,some i⟩ =
      some (c.parent socket task,some (c.worker socket task)) := by
  have launch (answer : Option Tasks.TaskId) :=
    EchoTransfer.one (o := o) (n := n) (v := ⟨socket,answer⟩) ok h.ready
      ⟨signedSocket h.signed,fun i _ => fresh c socket task i⟩
  have same : EchoTransfer.next (c.parent socket task) socket = c.parent socket task := by
    simp [EchoTransfer.next,Cells.parent]
    funext l
    by_cases e : l = 27 <;> simp [setSlot,e]
  constructor
  · simpa only [EchoTransfer.restored,same,Option.isSome_none,Bool.false_eq_true,if_false,
      EchoTransfer.projects,Option.map_none] using launch none
  · intro i
    simpa only [EchoTransfer.restored,same,Option.isSome_some,if_true,
      EchoTransfer.projects,Option.map_some] using launch (some i)

#print axioms Fork.detach
#print axioms Fork.operands
end Makoto.S1.HostLive.StaticFlow.EchoParent
