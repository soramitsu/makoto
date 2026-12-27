import HostSpawn
import EchoSharedEntry

/-! Connect the decoded pair of clones and the spawn at Echo site 54
    to the operand evaluator and the scheduler. The counter tag is a
    registry label, erased in the local shared value. -/
namespace Makoto.S1.EchoSpawn
open EchoShared SharedCells HostSpawn Tasks Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure Args where
  mutexId : Nat
  counterId : Nat
  counterTag : Nat
  socket : Int
  limit : Int

def Args.mu (a : Args) := mutexHandle a.mutexId
def Args.count (a : Args) := counter a.counterId a.counterTag

def request (q : Snapshot) (a : Args) : Request :=
  ⟨35,14,q.slots,child a.mu a.count a.socket a.limit,[a.mu,a.count]⟩

def intact (q : Snapshot) (a : Args) : Prop :=
  holds q.slots a.mu a.count ∧ ready q.slots ∧
  q.slots 27 = some (Value.num .i64 a.socket) ∧
  q.slots 21 = some (Value.num .u64 a.limit)

def legal (q : Snapshot) (a : Args) : Bool :=
  (q.slots 31).isNone && (q.slots 32).isNone &&
  (q.slots 33).isNone && (q.slots 34).isNone &&
  decide (0 < a.mutexId ∧ 0 < a.counterId ∧ a.mutexId ≠ a.counterId) &&
  decide (Ty.i64.Fits a.socket ∧ Ty.u64.Fits a.limit) &&
  HostSpawn.accepts q (request q a)

def read (q : Snapshot) (tag : Tag) : Option Args :=
  match q.slots 12,q.slots 17,q.slots 27,q.slots 21 with
  | some (.shared (.mutex i)),some (.shared (.atomic j)),
      some (.scalar (.num .i64 x)),some (.scalar (.num .u64 y)) => some ⟨i,j,tag,x,y⟩
  | _,_,_,_ => none

def prepare (p : Schema.Program) (q : Snapshot) (tag : Tag) : Option Args :=
  if check p then (read q tag).filter (legal q) else none

variable {p : Schema.Program} {q : Snapshot} {a : Args} {tag : Tag}

theorem readIff :
    read q tag = some a ↔
      holds q.slots a.mu a.count ∧ q.slots 27 = some (Value.num .i64 a.socket) ∧
      q.slots 21 = some (Value.num .u64 a.limit) ∧ a.counterTag = tag := by
  constructor
  · unfold read
    split
    case h_2 => intro h; cases h
    rename_i i j x y left right conn lim
    intro eq
    cases eq
    exact ⟨⟨left,right⟩,conn,lim,rfl⟩
  · obtain ⟨i,j,u,x,y⟩ := a
    rintro ⟨⟨left,right⟩,conn,lim,h⟩
    change u = tag at h
    subst u
    unfold read
    rw [left,right,conn,lim]
    rfl

theorem checked :
    prepare p q tag = some a ↔
      check p = true ∧ intact q a ∧ a.counterTag = tag ∧
      (0 < a.mutexId ∧ 0 < a.counterId ∧ a.mutexId ≠ a.counterId) ∧
      (Ty.i64.Fits a.socket ∧ Ty.u64.Fits a.limit) ∧ HostSpawn.accepts q (request q a) = true := by
  unfold prepare
  split
  · rename_i ok
    simp only [Option.filter_eq_some_iff,readIff,legal,Bool.and_eq_true,Option.isNone_iff_eq_none,
      decide_eq_true_eq,intact,ready,ok,true_and]
    constructor
    · rintro ⟨⟨live,conn,lim,t⟩,⟨⟨⟨⟨⟨⟨e,f⟩,g⟩,h⟩,ids⟩,bounds⟩,grant⟩⟩
      exact ⟨⟨live,⟨e,f,g,h⟩,conn,lim⟩,t,ids,bounds,grant⟩
    · rintro ⟨⟨live,⟨e,f,g,h⟩,conn,lim⟩,t,ids,bounds,grant⟩
      exact ⟨⟨live,conn,lim,t⟩,⟨⟨⟨⟨⟨⟨e,f⟩,g⟩,h⟩,ids⟩,bounds⟩,grant⟩⟩
  · rename_i bad
    simp [bad]

theorem window (ok : prepare p q tag = some a) (o : Heap.Oracle) (n : Nat) :
    extract p = some (setup,launch) ∧
    run o a.mu a.count launch n (parent a.mu a.count) =
      some (n,.worker (request q a).tag (request q a).dst (parent a.mu a.count)
        (EchoShared.worker a.mu a.count)) ∧
    cloneArgs q.slots o n = some (n,values a.mu a.count a.socket a.limit,(request q a).residual) ∧
    (request q a).residual 35 = none ∧
    (HostSpawn.worker (request q a)).grants = bundle (EchoShared.worker a.mu a.count) [] ∧
    (∃ t, forward (HostSpawn.worker (request q a)).slots =
      some (values a.mu a.count a.socket a.limit,t) ∧ t 1 = none ∧ t 2 = none ∧
      t 0 = some (Value.num .i64 a.socket) ∧ t 3 = some (Value.num .u64 a.limit)) := by
  obtain ⟨code,⟨live,free,conn,lim⟩,_,_,_,rule⟩ := checked.mp ok
  have atSite := of_decide_eq_true (Bool.and_eq_true_iff.mp code).2
  exact ⟨atSite,(windows code atSite o n a.mu a.count).2,collected o n live free conn lim,
    (accepted.mp rule).1,rfl,sent a.mu a.count a.socket a.limit⟩

theorem resumed (ok : prepare p q tag = some a) (j : Option TaskId) :
    intact (reply q (request q a) j) a ∧
    (reply q (request q a) j).slots 35 = some (.optional (j.map Value.task)) ∧
    (∀ k, k ≠ 35 → (reply q (request q a) j).slots k = q.slots k) ∧
    (∀ x, permits (reply q (request q a) j) x ↔
      permits q x ∨ ∃ i, j = some i ∧ x = .worker i 14) := by
  obtain ⟨dst,other,_,grants⟩ := returned q (request q a) j
  refine ⟨?_,dst,other,grants⟩
  have keep := (checked.mp ok).2.1
  simp only [intact,holds,ready,reply,request,setSlot] at keep ⊢
  simpa using keep

theorem scheduled {X F : Type} [DecidableEq X] {machine : Tasks.Machine Snapshot X F}
    {r after : Tasks.Pool Snapshot X} {root : Tag} {spec : Tasks.Spec Snapshot X}
    (ok : prepare p q tag = some a)
    (dispatcher : machine.dispatch q = issue q (request q a))
    (good : Good permits r) (valid : r.Valid spec root)
    (live : r.tasks.read mainId = some (.live 10 q))
    (ran : Fire machine r mainId 10 (machine.dispatch q) (.running after)) :
    Step machine (.running r) (.running after) ∧
    Good permits after ∧ after.cells = r.cells ∧
    ((after.tasks.read mainId = some (.live 10 (reply q (request q a) none)) ∧
      after.tasks.next = r.tasks.next ∧ after.tasks.read r.tasks.next = none) ∨
     (after.tasks.read mainId = some (.live 10 (reply q (request q a) (some r.tasks.next))) ∧
      after.tasks.next = r.tasks.next + 1 ∧
      after.tasks.read r.tasks.next = some (.live 14 (HostSpawn.worker (request q a))) ∧
      ∀ k, Holds permits after k (.worker r.tasks.next 14) ↔ k = mainId)) := by
  have step := Step.schedule live ran
  rw [dispatcher] at ran
  exact ⟨step,preserved (checked.mp ok).2.2.2.2.2 good valid live ran⟩

theorem fromBytes {bs : List UInt8} (ok : EchoShared.verify bs = true) :
    ∃ p, (∀ v, Raw.Represents bs v ↔ v = p) ∧
      ∀ (q : Snapshot) (tag : Tag) (a : Args),
        prepare p q tag = some a ↔ read q tag = some a ∧ legal q a = true := by
  simp only [EchoShared.verify,Option.any_eq_true] at ok
  obtain ⟨p,dec,pass⟩ := ok
  rw [EchoLock.decodeExact] at dec
  refine ⟨p,Raw.uniqueAt dec,?_⟩
  intro q tag a
  simp only [prepare,pass,ite_true,Option.filter_eq_some_iff]

#print axioms checked
#print axioms window
#print axioms resumed
#print axioms scheduled
#print axioms fromBytes
end Makoto.S1.EchoSpawn
