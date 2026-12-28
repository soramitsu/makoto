import EchoSharedValues

/-! Interpret both allocation results as shared values in an ordinary
    frame. A denied second allocation releases the first wrapper.
    Setup takes the results of the two cell constructors as inputs. -/
namespace Makoto.S1.EchoShared
open Schema SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def install (s : LocalFrame) (m a : Handle) :=
  setSlot (setSlot s 12 (some (wrapped m))) 17 (some (wrapped a))

def allocate (o : Heap.Oracle) (n : Nat) (h : Handle) : Option (Nat × Option V) := do
  let some (.allocated result,k) := Heap.run o n (.sharedTryNew (raw h)) | none
  return (k,result.map Value.shared)

def build (o : Heap.Oracle) (n : Nat) (s : LocalFrame) (m a : Handle) :
    Option (Nat × Option Nat × LocalFrame) := do
  guard ((s 12).isNone && (s 17).isNone)
  let (i,x) ← allocate o n m
  let some mutex := x | return (i,some 2,s)
  let t := setSlot s 12 (some mutex)
  let (j,y) ← allocate o i a
  let some count := y | return (j,some 2,← dropPlace t ⟨12,[]⟩)
  return (j,none,setSlot t 17 (some count))

def result (o : Heap.Oracle) (n : Nat) (s : LocalFrame) (m a : Handle) :
    Nat × Option Nat × LocalFrame :=
  if o n then
    if o (n+1) then (n+2,none,install s m a) else (n+2,some 2,s)
  else (n+1,some 2,s)

def child (m a : Handle) (socket port : Int) : LocalFrame
  | 0 => some (Value.num .i64 socket)
  | 1 => some (wrapped m)
  | 2 => some (wrapped a)
  | 3 => some (Value.num .u64 port)
  | _ => none

def forward (s : LocalFrame) := operands s [.copy 0,.move 1,.move 2,.copy 3]

variable {s : LocalFrame} {m a : Handle} {socket port : Int}

theorem setupValues (m a : Handle) (o : Heap.Oracle) (n : Nat)
    (vacant : s 12 = none) (empty : s 17 = none) :
    build o n s m a = some (result o n s m a) := by
  let t := setSlot s 12 (some (wrapped m))
  have released := dropped (h := m) (s := t) (i := 12) (if_pos rfl)
  have reset : setSlot t 12 none = s := by
    funext i
    by_cases eq : i = 12
    · simp [setSlot,eq,vacant]
    · simp [setSlot,t,eq]
  rw [reset] at released
  have clean : dropPlace (setSlot s 12 (some (Value.shared (raw m)))) ⟨12,[]⟩ = some s := released
  cases first : o n <;> cases second : o (n+1) <;>
    simp [build,allocate,Heap.run,result,vacant,empty,guard,first,second,clean,install,wrapped]

theorem sent (m a : Handle) (socket port : Int) :
    let q := child m a socket port
    ∃ t, forward q = some (values m a socket port,t) ∧
      t 1 = none ∧ t 2 = none ∧ t 0 = q 0 ∧ t 3 = q 3 := by
  let q := child m a socket port
  let t := setSlot q 1 none
  let u := setSlot t 2 none
  have sock : operand q (.copy 0) = some (Value.num .i64 socket,q) := rfl
  have one : operand q (.move 1) = some (wrapped m,t) := moved (s := q) (i := 1) (h := m) rfl
  have two : operand t (.move 2) = some (wrapped a,u) := moved (s := t) (i := 2) (h := a) rfl
  have last : operand u (.copy 3) = some (Value.num .u64 port,u) := rfl
  refine ⟨u,?_,rfl,rfl,rfl,rfl⟩
  change forward q = _
  simp [forward,operands,sock,one,two,last,values]

theorem complete {bs : List UInt8} (verified : verifyLoop bs = true)
    (o : Heap.Oracle) (n : Nat) (m a : Handle)
    (vacant : s 12 = none) (empty : s 17 = none)
    (free : ready s) (conn : s 27 = some (Value.num .i64 socket))
    (limit : s 21 = some (Value.num .u64 port)) :
    ∃ p xs initial ops, (∀ q, Raw.Represents bs q ↔ q = p) ∧
      gaps p = some xs ∧ extract p = some (initial,ops) ∧
      run o m a initial n [] = some (outcome o n m a) ∧
      build o n s m a = some (result o n s m a) ∧
      (o n = true → o (n+1) = true →
        let live := install s m a
        build o n s m a = some (n+2,none,live) ∧
        run o m a initial n [] = some (n+2,.more (parent m a)) ∧
        run o m a ops (n+2) (parent m a) =
          some (n+2,.worker 14 35 (parent m a) (worker m a)) ∧
        cloneArgs live o (n+2) = some (n+2,values m a socket port,live) ∧
        ∃ t, forward (child m a socket port) = some (values m a socket port,t) ∧
          t 1 = none ∧ t 2 = none) := by
  obtain ⟨p,xs,initial,ops,unique,_,read,code,all⟩ := loopFromBytes verified
  obtain ⟨setup,loops⟩ := all o n m a
  refine ⟨p,xs,initial,ops,unique,read,code,setup,setupValues m a o n vacant empty,fun first second => ?_⟩
  obtain ⟨_,_,refs,getRefs,launch⟩ := loops [] (parent m a) .start
  have eq : project (parent m a) = some (parent m a) := rfl
  rw [eq] at getRefs
  cases getRefs
  obtain ⟨t,pass,one,two,_⟩ := sent m a socket port
  have built := setupValues m a o n vacant empty
  simp only [result,outcome,first,second,ite_true] at built setup
  exact ⟨built,setup,launch,collected o (n+2) (s := install s m a) ⟨rfl,rfl⟩ free conn limit,
    t,pass,one,two⟩

#print axioms setupValues
#print axioms sent
#print axioms complete
end Makoto.S1.EchoShared
