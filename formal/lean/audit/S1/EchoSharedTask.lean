import EchoSharedRun

/-! Transfer the handle slots to the scheduler's rights relation and
    resolve the worker's first shared parameter at the lock site.
    Between the two windows the loop must retain the parent slots. -/
namespace Makoto.S1.EchoShared
open Schema SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Tasks.Rights Raw.Full

def cells (s : Slots) := s.filterMap Prod.snd

def bundle (s : Slots) (workers : List (Tasks.TaskId × Tasks.Tag)) : Bundle :=
  ⟨cells s,workers⟩

def mutexHandle (i : Nat) : Handle := ⟨i,.mutex,2⟩
def counter (i tag : Nat) : Handle := ⟨i,.atomic,tag⟩

def resolve (s : Slots) (i : Nat) : Option Nat := do
  let some h ← get s i | none
  let .mutex := h.kind | none
  guard (h.tag = 2)
  return h.id

def frame (s : Slots) (store : Store) : EchoLock.Frame := ⟨store,resolve s⟩

variable {p : Schema.Program} {stmt : Stmt} {next : Raw.Window} {m a : Handle}
  {i j tag n : Nat} {st : Store} {x y old : EchoLock.V}

theorem permitted {V F : Type} [DecidableEq V] (machine : Tasks.Machine Bundle V F)
    (workers : List (Nat × Nat)) (tag : Nat) (m a : Handle) :
    Transfer rights machine (bundle (parent m a) workers)
      (dispatch (bundle (parent m a) workers) (cells (worker m a)) tag) := by
  apply (transfer _).mpr
  intro h mem
  change h ∈ [a,m]
  change h ∈ [m,a] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
  exact Or.symm mem

theorem afterSpawn {V F : Type} [DecidableEq V] (machine : Tasks.Machine Bundle V F)
    (r : Tasks.Pool Bundle V) (i t tag : Nat) (workers : List (Nat × Nat)) (m a : Handle)
    (out : Tasks.State Bundle V F) :
    let q := bundle (parent m a) workers
    Tasks.Fire machine r i t (dispatch q (cells (worker m a)) tag) out ↔
      out = .running (r.resume i t q) ∨
      out = .running {r with tasks := (r.resume i t (bundle (parent m a)
        ((r.tasks.next,tag)::workers))).tasks.push (.live tag (bundle (worker m a) []))} :=
  SharedCells.spawn machine r i t out

theorem locked (checked : check p = true) (site : EchoLock.site stmt = true) (pos : 0 < i)
    (left : load st ⟨16,[]⟩ = some x) (right : load st ⟨17,[]⟩ = some y)
    (ok : fits p false 64 (.Int .U64) x && fits p false 64 (.Int .U64) y)
    (j tag : Nat) :
    EchoLock.capture p stmt (frame (worker (mutexHandle i) (counter j tag)) st) =
      some ⟨i,x,y⟩ := by
  have prog : EchoLock.program p = true := by
    simp only [check,Bool.and_eq_true] at checked
    exact checked.1.1.1.1
  have id : resolve (worker (mutexHandle i) (counter j tag)) 1 = some i := rfl
  simp only [EchoLock.capture,prog,site,Bool.and_self,frame,id,guard,pos,ite_true,
    pure,bind,Option.bind,left,right,ok]

theorem fromWorker (checked : check p = true) (site : EchoLock.site stmt = true) (pos : 0 < i)
    (left : load st ⟨16,[]⟩ = some x) (right : load st ⟨17,[]⟩ = some y)
    (ok : fits p false 64 (.Int .U64) x && fits p false 64 (.Int .U64) y)
    (j tag : Nat) {r : EchoLock.Pool} (present : r.cells.read i = some ⟨.mutex,2,old⟩)
    (machine : EchoLock.Machine) (model : EchoLock.Model) (b : Raw.Budget) (fuel : Nat)
    (k : EchoLock.K) (task t : Nat) (out : EchoLock.State) :
    let s := frame (worker (mutexHandle i) (counter j tag)) st
    Tasks.Fire machine r task t (EchoLock.request model p b fuel stmt s k) out ↔
      out = EchoLock.commit r task t s k i (EchoLock.run p b fuel ⟨i,x,y⟩ old) :=
  EchoLock.fire (locked checked site pos left right ok j tag) present

def verifyLock (bs : List UInt8) := (EchoLock.decode bs).any fun p =>
  check p && (EchoLock.locate p).any fun pair => EchoLock.site pair.1

theorem fromBytes {bs : List UInt8} (ok : verifyLock bs = true) :
    ∃ p stmt next, (∀ q, Raw.Represents bs q ↔ q = p) ∧ check p = true ∧
      EchoLock.locate p = some (stmt,next) ∧ EchoLock.site stmt = true ∧
      extract p = some (setup,launch) ∧
      ∀ (o : Heap.Oracle) (n : Nat) (m a : Handle),
        run o m a setup n [] = some (outcome o n m a) ∧
        run o m a launch n (parent m a) = some (n,.worker 14 35 (parent m a) (worker m a)) := by
  simp only [verifyLock,Option.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨p,read,ok,⟨stmt,next⟩,atLock,site⟩ := ok
  rw [EchoLock.decodeExact] at read
  have code := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  exact ⟨p,stmt,next,Raw.uniqueAt read,ok,atLock,site,code,windows ok code⟩

#print axioms permitted
#print axioms afterSpawn
#print axioms fromWorker
#print axioms fromBytes
end Makoto.S1.EchoShared
