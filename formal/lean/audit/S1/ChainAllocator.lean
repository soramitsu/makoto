import ChainRanges
import ChainDecode

/-! The allocation statement supplies the result slot and the copied
operand. Compare its specialized execution with ordinary argument staging,
the heap oracle at any cursor, result installation, and the two switch
arms. Every attempt advances the cursor, including an allocation refusal. -/
namespace Makoto.S1.Chain

def runAllocator (p : Schema.Program) (stmt : Schema.Stmt) (s : Frame)
    (grant : Bool) : Option (Bool × Frame) := do
  let ⟨8,some dst,[(0,.copy 4)],[],[]⟩ ← binding p stmt | none
  allocate dst s grant

private def switchOption (dst : Nat) (u : Frame) : Option (Bool × Frame) := do
  let (v,f) ← operand u (.move dst)
  let bindBox := Switch.Pattern.bind 1 [some (dst+1)]
  if Switch.acceptsPattern bindBox v then
    return (true,← Switch.install (.move dst) bindBox v f)
  guard (Switch.acceptsPattern .none v)
  return (false,← Switch.install (.move dst) .none v f)

def runBox (plan : Mixed.Plan) (dst : Nat) (s : Frame) (oracle : Heap.Oracle)
    (cursor : Nat) : Option ((Bool × Frame) × Nat) := do
  let (saved,entry) ← Mixed.prepare s plan
  let x ← readSlot entry 0
  let (.allocated opt,next) ← Heap.run oracle cursor (.boxTryNew x) | none
  let u ← Mixed.finish plan saved entry (.optional (opt.map Value.box))
  (switchOption dst u).map fun y => (y,next)

variable {p : Schema.Program} {stmt : Schema.Stmt} {s : Frame} {dst : Nat} {x : Int}

theorem run_allocator_of (plan : binding p stmt = some (allocPlan dst))
    (s : Frame) (grant : Bool) : runAllocator p stmt s grant = allocate dst s grant := by
  unfold runAllocator
  rw [plan]
  rfl

theorem allocator_ok (plan : binding p stmt = some (allocPlan dst))
    (slot : s 4 = some (.num .u8 x)) (empty : s dst = none ∧ s (dst+1) = none)
    (oracle : Heap.Oracle) (cursor : Nat) :
    ∃ t, runAllocator p stmt s (oracle cursor) = some (oracle cursor,t) ∧
      runBox (allocPlan dst) dst s oracle cursor = some ((oracle cursor,t),cursor+1) := by
  let e := setSlot (fun _ => none) 0 (some (.num .u8 x))
  have copied : operand s (.copy 4) = some (.num .u8 x,s) := by
    simp [operand,readSlot,slot,Value.num,Value.allowed,guard]
  have valid : (allocPlan dst).check s = true := by
    simp [Mixed.Plan.check,allocPlan,Mixed.Plan.formals,Mixed.independent,empty.1]
  have prep : Mixed.prepare s (allocPlan dst) = some (s,e) := by
    simp only [Mixed.prepare,valid]
    simp only [allocPlan,Mixed.stage,copied]
    rfl
  have seen : readSlot e 0 = some (.num .u8 x) := by
    simp [e,readSlot,setSlot,Value.num,Value.allowed,guard]
  have finish (v : Value) : Mixed.finish (allocPlan dst) s e v = some (setSlot s dst (some v)) :=
    rfl
  have same : runBox (allocPlan dst) dst s oracle cursor =
      (allocate dst s (oracle cursor)).map (fun y => (y,cursor+1)) := by
    simp only [runBox,prep,seen,Heap.run,finish,allocate,copied,Bind.bind,Option.bind]
    rfl
  rw [run_allocator_of plan,same]
  obtain ⟨yes,no⟩ := allocate_ok slot empty
  cases oracle cursor
  · exact ⟨_,no,by rw [no]; rfl⟩
  · exact ⟨_,yes,by rw [yes]; rfl⟩

end Makoto.S1.Chain
