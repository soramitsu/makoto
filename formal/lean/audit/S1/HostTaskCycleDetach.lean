import HostTaskCycleFrame

/-! Check the actual option left by a scheduler reply at site 55.
    A grant must carry the currently expected id. Consuming its
    task right preserves both cells, even after earlier denials. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Mutex (Start generic)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget}
    {q u w : Start} {m : Driver emptyObs} {o : Heap.Oracle}
    {j : Post.Task} {stop final : Post.Config} {ops : List Nat}

open Worker.Joint.Single (cells)

open Again
namespace Cycle
variable {x : Int} {c t : Start} {worker : Raw.Budget} {r : Mutex.Table}

variable {s : Stamp} {yes : Bool} {misses : Nat}

def reply (s : Stamp) (q : Start) : Option Bool :=
  match q.aux 35 with
  | some (.optional none) => some false
  | some (.optional (some (.task i))) => if i == s.fresh then some true else none
  | _ => none

theorem accepted (s : Stamp) (q : Start) (yes : Bool) :
    reply s (Mutex.Accept.back q (s.chosen yes)) = some yes := by
  cases yes <;> simp [reply,Mutex.Accept.back,Stamp.chosen,HostSpawn.answer,setSlot]

theorem noReuse {i : Nat} (old : i ≠ s.fresh) :
    reply s (Mutex.Accept.back q (some i)) = none := by
  simp [reply,Mutex.Accept.back,HostSpawn.answer,setSlot,old]

theorem detached (checked : EchoDetach.check p = true) (frame : q.aux = s.frame.slots)
    (yes : Bool) (misses : Nat) :
    let j := s.chosen yes
    let before := Post.working (Mutex.Accept.back q j) j
    let after := (s.next yes misses).frame
    EchoDetach.run p before = some (j,after) ∧
    (∀ i, j = some i → HostSpawn.permits before (.worker i 14)) ∧
    (∀ i tag, ¬ HostSpawn.permits after (.worker i tag)) := by
  intro j old new
  have grants : s.frame.grants = Post.source.grants := by
    unfold Stamp.frame
    split <;> rfl
  let a := cells.args 1 0
  have eq : old = HostSpawn.reply s.frame (EchoSpawn.request s.frame a) j := by
    simp only [old,Post.working,Mutex.Accept.back,frame,HostSpawn.reply,EchoSpawn.request,grants]
  refine ⟨?_,?_,fun i => Stamp.unowned _ i⟩
  · rw [eq,EchoDetach.routed checked s.available _ _ (fun i _ => s.unowned i)]
    rw [Stamp.retained s yes misses]
  intro i here
  rw [eq,here]
  exact .inr ⟨(i,14),by simp [HostSpawn.reply,EchoSpawn.request,SharedCells.resume],rfl⟩

def erase (q : Start) := {q with aux := setSlot q.aux 35 none}

def consume (p : Schema.Program) (b : Raw.Budget) (q : Start) :
    Option (Stamp × Bool × Start) := do
  let s ← clock (erase q) 5 0
  guard (snapshot (erase q) s && EchoDetach.check p)
  let yes ← reply s q
  let j := s.chosen yes
  let c ← Post.walk p b j (Post.before j ++ Post.later j) q.ctrl
  guard (Post.finished j c && c.ticks == q.ctrl.ticks + 4)
  let (id,t) ← EchoDetach.run p (Post.working q j)
  guard (id == j && t.grants.workers.isEmpty)
  return (s,yes,⟨c,q.data,t.slots⟩)

structure Consumed (p : Schema.Program) (b : Raw.Budget)
    (q : Start) (s : Stamp) (yes : Bool) (u : Start) : Prop where
  timing : clock (erase q) 5 0 = some s
  prior : snapshot (erase q) s = true
  checked : EchoDetach.check p = true
  read : reply s q = some yes
  path : Post.Trace p b (s.chosen yes)
    (Post.before (s.chosen yes) ++ Post.later (s.chosen yes)) q.ctrl u.ctrl
  finished : Post.finished (s.chosen yes) u.ctrl = true
  time : u.ctrl.ticks = q.ctrl.ticks + 4
  same : u.data = q.data
  run : ∃ t, EchoDetach.run p (Post.working q (s.chosen yes)) = some (s.chosen yes,t) ∧
    t.grants.workers = [] ∧ u.aux = t.slots

theorem consumed (ok : consume p b q = some (s,yes,u)) : Consumed p b q s yes u := by
  simp only [consume,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,Prod.exists,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,timing,_,⟨prior,checked⟩,_,read,_,path,_,⟨finished,cost⟩,_,r,ran,_,
    ⟨rfl,empty⟩,rfl,rfl,rfl⟩ := ok
  exact ⟨timing,prior,checked,read,Post.traced path,finished,cost,rfl,r,ran,empty,rfl⟩

theorem Consumed.progress (path : Consumed p b q s yes u) : Passage p b q.ctrl u.ctrl :=
  convertedPath path.path (by cases yes <;> simp [Stamp.chosen,Post.before])

theorem rebound (ok : reply s q = some yes) :
    Mutex.Accept.back (erase q) (s.chosen yes) = q := by
  have held : q.aux 35 = some (HostSpawn.answer (s.chosen yes)) := by
    unfold reply at ok
    split at ok <;> try contradiction
    · cases ok; assumption
    split at ok <;> try contradiction
    rename_i atSlot eq
    cases ok
    rw [beq_iff_eq.mp eq] at atSlot
    exact atSlot
  cases q
  simp only [Mutex.Accept.back,erase,Node.mk.injEq,true_and] at held ⊢
  funext i
  by_cases same : i = 35 <;> simp [setSlot,same,held]

theorem Consumed.released (h : Consumed p b q s yes u) (free : Separate q) (misses : Nat) :
    u.aux = (s.next yes misses).frame.slots ∧
    (∀ i, s.chosen yes = some i → HostSpawn.permits (Post.working q (s.chosen yes)) (.worker i 14)) ∧
    (∀ i tag, ¬ HostSpawn.permits (s.next yes misses).frame (.worker i tag)) := by
  have apart : Separate (erase q) := by
    intro i atSlot
    by_cases eq : i = 35
    · simp [erase,setSlot,eq] at atSlot
    simp [erase,setSlot,eq] at atSlot
    exact free i atSlot
  have slots := owned (clocked h.timing).2.1 h.prior apart
  have actual := detached h.checked slots yes misses
  simp only [rebound h.read] at actual
  obtain ⟨_,ran,_,same⟩ := h.run
  cases Option.some.inj (actual.1.symm.trans ran)
  exact ⟨same,actual.2⟩

#print axioms accepted
#print axioms noReuse
#print axioms detached
#print axioms consumed
#print axioms Consumed.progress
#print axioms rebound
#print axioms Consumed.released
end Cycle
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
