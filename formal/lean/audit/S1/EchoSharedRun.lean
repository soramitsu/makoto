import EchoSharedCore

/-! Execute the handle slots of each extracted window. The constructor
    arguments are the cell identities supplied by the scheduler. Absence
    of a local and a failed allocation are distinct states. -/
namespace Makoto.S1.EchoShared
open Schema SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Slots := List (Nat × Option Handle)

def get : Slots → Nat → Option (Option Handle)
  | [],_ => none
  | (j,x)::rest,i => if i = j then some x else get rest i

def remove (s : Slots) (i : Nat) : Slots := s.filter fun item => item.1 != i

inductive Event where
  | more (s : Slots)
  | exit (status : String) (s : Slots)
  | worker (callee dst : Nat) (parent child : Slots)

def advance (o : Heap.Oracle) (m a : Handle) (n : Nat) (s : Slots) :
    Op → Option (Nat × Event)
  | .take _ d 24 7 => some (n,.more ((d,some m)::s))
  | .zero _ d 23 => some (n,.more ((d,some a)::s))
  | .take _ d i src => do
    guard (i = 33 ∨ i = 34)
    let some h ← get s src | none
    let some (.allocated out,k) := Heap.run o n (.sharedTryNew h) | none
    return (k,.more ((d,out)::remove s src))
  | .unwrap _ src _ d _ _ drop code => do
    let r ← get s src
    let t := remove s src
    match r with
    | some h => return (n,.more ((d,some h)::t))
    | none =>
      match drop with
      | none => return (n,.exit code t)
      | some (_,j) =>
        let some _ ← get t j | none
        return (n,.exit code (remove t j))
  | .move _ d src => do
    let some h ← get s src | none
    return (n,.more ((d,some h)::remove s src))
  | .copy _ d i src => do
    guard (i = 31 ∨ i = 32)
    let some h ← get s src | none
    let some (.cloned y,k) := Heap.run o n (.sharedClone h) | none
    return (k,.more ((d,some y)::s))
  | .spawn _ d i _ x y _ => do
    let some u ← get s x | none
    let t := remove s x
    let some v ← get t y | none
    return (n,.worker i d (remove t y) [(1,some u),(2,some v)])
  | _ => none

def run (o : Heap.Oracle) (m a : Handle) :
    List Op → Nat → Slots → Option (Nat × Event)
  | [],n,s => some (n,.more s)
  | op::ops,n,s => do
    let (k,r) ← advance o m a n s op
    match r with
    | .more t => run o m a ops k t
    | _ => return (k,r)

def parent (m a : Handle) : Slots := [(17,some a),(12,some m)]
def worker (m a : Handle) : Slots := [(1,some m),(2,some a)]

def outcome (o : Heap.Oracle) (n : Nat) (m a : Handle) : Nat × Event :=
  if o n then
    if o (n+1) then (n+2,.more (parent m a)) else (n+2,.exit "2" [])
  else (n+1,.exit "2" [])

variable {p : Schema.Program} {initial loop : List Op}

theorem setupResult (o : Heap.Oracle) (n : Nat) (m a : Handle) :
    run o m a setup n [] = some (outcome o n m a) := by
  have one : run o m a setup n [] =
      (if o n then run o m a (setup.drop 3) (n+1) [(10,some m)]
       else some (n+1,.exit "2" [])) := by
    simp [run,setup,advance,get,remove,Heap.run,guard]
    cases o n <;> rfl
  rw [one]
  cases first : o n
  · simp [outcome,first]
  · simp only [outcome,first,ite_true]
    simp [run,setup,advance,get,remove,Heap.run,guard,parent]
    cases o (n+1) <;> rfl

theorem launchResult (o : Heap.Oracle) (n : Nat) (m a : Handle) :
    run o m a launch n (parent m a) = some (n,.worker 14 35 (parent m a) (worker m a)) := by
  rfl

theorem windows (ok : check p = true) (read : extract p = some (initial,loop))
    (o : Heap.Oracle) (n : Nat) (m a : Handle) :
    run o m a initial n [] = some (outcome o n m a) ∧
    run o m a loop n (parent m a) = some (n,.worker 14 35 (parent m a) (worker m a)) := by
  have exactCode := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  rw [read] at exactCode
  cases exactCode
  exact ⟨setupResult o n m a,launchResult o n m a⟩

#print axioms windows
end Makoto.S1.EchoShared
