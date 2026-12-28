import EchoSharedLoop
import SharedValues
import HostWriteSet

/-! Real operand reads, moves and drops for the two shared arguments.
    The intervening host operations preserve the same slots in the
    ordinary store. Scheduler operations use the address-free frame. -/
namespace Makoto.S1.EchoShared
open Schema SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev LocalFrame := Makoto.S1.Frame
abbrev V := Makoto.S1.Value

def putCopy (o : Heap.Oracle) (n src temp dst : Nat) (s : LocalFrame) :
    Option (Nat × LocalFrame) := do
  let (k,t) ← duplicate o n src temp s
  let (x,u) ← operand t (.move temp)
  guard ((u dst).isNone)
  return (k,setSlot u dst (some x))

theorem putCopyOk {s : LocalFrame} {i j k : Nat} {h : Handle}
    (source : s i = some (wrapped h)) (temp : s j = none) (dest : s k = none)
    (o : Heap.Oracle) (n : Nat) :
    putCopy o n i j k s = some (n,setSlot s k (some (wrapped h))) := by
  have taken := moved (s := setSlot s j (some (wrapped h))) (h := h) (i := j) (if_pos rfl)
  have restore : setSlot (setSlot s j (some (wrapped h))) j none = s := by
    funext l
    by_cases eq : l = j
    · simp [setSlot,eq,temp]
    · simp [setSlot,eq]
  rw [restore] at taken
  simp [putCopy,(copied o n source temp).1,taken,dest,guard]

def values (m a : Handle) (socket port : Int) : List V :=
  [Value.num .i64 socket,wrapped m,wrapped a,Value.num .u64 port]

def cloneArgs (s : LocalFrame) (o : Heap.Oracle) (n : Nat) : Option (Nat × List V × LocalFrame) := do
  let (k,t) ← putCopy o n 12 31 32 s
  let (l,u) ← putCopy o k 17 33 34 t
  let (vs,v) ← operands u [.copy 27,.move 32,.move 34,.copy 21]
  return (l,vs,v)

def holds (s : LocalFrame) (m a : Handle) :=
  s 12 = some (wrapped m) ∧ s 17 = some (wrapped a)

def ready (s : LocalFrame) := s 31 = none ∧ s 32 = none ∧ s 33 = none ∧ s 34 = none

variable {s t : LocalFrame} {m a : Handle} {socket port : Int}

theorem collected (o : Heap.Oracle) (n : Nat) (live : holds s m a) (free : ready s)
    (conn : s 27 = some (Value.num .i64 socket)) (limit : s 21 = some (Value.num .u64 port)) :
    cloneArgs s o n = some (n,values m a socket port,s) := by
  obtain ⟨mHere,aHere⟩ := live
  obtain ⟨u,v,w,x⟩ := free
  let s1 := setSlot s 32 (some (wrapped m))
  let s2 := setSlot s1 34 (some (wrapped a))
  let s3 := setSlot s2 32 none
  have first : putCopy o n 12 31 32 s = some (n,s1) :=
    putCopyOk mHere u v o n
  have second : putCopy o n 17 33 34 s1 = some (n,s2) :=
    putCopyOk (h := a) (by simpa [s1,setSlot] using aHere) (by simpa [s1,setSlot] using w) (by simpa [s1,setSlot] using x) o n
  have copySocket : operand s2 (.copy 27) = some (Value.num .i64 socket,s2) := by
    rw [operand,readSlot,show s2 27 = _ from conn]
    rfl
  have take1 : operand s2 (.move 32) = some (wrapped m,s3) :=
    moved (by simp [s2,s1,setSlot])
  have take2 : operand s3 (.move 34) = some (wrapped a,s) := by
    have back : setSlot s3 34 none = s := by
      funext l
      by_cases h : l = 34
      · simp [h,setSlot,x]
      by_cases g : l = 32 <;> simp [s3,s2,s1,h,g,setSlot,v]
    have take := moved (h := a) (i := 34) (s := s3) (by simp [s3,s2,setSlot])
    rw [back] at take
    exact take
  have copyPort : operand s (.copy 21) = some (Value.num .u64 port,s) := by
    rw [operand,readSlot,limit]
    rfl
  simp [cloneArgs,first,second,operands,copySocket,take1,take2,copyPort,values]

theorem finalDrops (live : holds s m a) :
    ∃ t, dropPlace s ⟨17,[]⟩ = some t ∧
      dropPlace t ⟨12,[]⟩ = some (setSlot (setSlot s 17 none) 12 none) := by
  exact ⟨_,dropped live.2,dropped (h := m) ((slot_frame _ _ (by decide : 12 ≠ 17)).trans live.1)⟩

theorem sync (live : holds s m a) {c : Sync.Call} {dst : Option Nat}
    (domain : (Sync.operation c dst).domain s) (post : (Sync.operation c dst).post s t) :
    holds t m a := ⟨syncSlots domain post live.1,syncSlots domain post live.2⟩

theorem host {p : Schema.Program} {f : Func} {xs : Raw.Block} {stmt : Stmt}
    {obs : Host.Observe HostLive.Inputs} {r : Host.Reply} {w u : Effects.World}
    {s t : Raw.Full.Store} (ok : safe p = true) (read : gaps p = some xs) (atSite : stmt ∈ xs)
    (ran : HostLive.step p f stmt.kind obs s w r = some (t,u)) :
    Raw.Full.Calls.Same 12 s t ∧ Raw.Full.Calls.Same 17 s t := by
  obtain ⟨one,two⟩ := outside ok read atSite
  exact ⟨(HostLive.outsideCall one ran).1,(HostLive.outsideCall two ran).1⟩

#print axioms collected
#print axioms finalDrops
#print axioms sync
#print axioms host
end Makoto.S1.EchoShared
