import HostTaskCycleClock

/-! A completed conversion leaves either the two shared roots alone
    or those roots and one copied error record. The ordinary scalar
    copies stay paired until the next denial overwrites them. -/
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

variable {s v : Stamp} {yes : Bool} {misses : Nat}

def Stamp.frame (s : Stamp) :=
  if s.denied == 0 then Post.source else EchoDetach.failure Post.source

def Stamp.chosen (s : Stamp) (yes : Bool) : Post.Task :=
  if yes then some s.fresh else none

theorem Stamp.available (s : Stamp) : EchoDetach.Free s.frame := by
  unfold Stamp.frame
  split
  · exact ⟨rfl,rfl,rfl,rfl,.inl rfl⟩
  exact ⟨rfl,rfl,rfl,rfl,.inr rfl⟩

theorem Stamp.unowned (s : Stamp) (i : Nat) : EchoDetach.FreshId s.frame i := by
  intro tag held
  rcases held with ⟨_,_,eq⟩|⟨w,mem,_⟩
  · cases eq
  unfold Stamp.frame at mem
  split at mem <;> cases mem

theorem Stamp.retained (s : Stamp) (yes : Bool) (misses : Nat) :
    (if (s.chosen yes).isSome then s.frame else EchoDetach.failure s.frame) =
      (s.next yes misses).frame := by
  cases yes
  · simp [Stamp.chosen,Stamp.next,Stamp.frame]
    split
    · rfl
    simp only [EchoDetach.failure,HostSpawn.Snapshot.mk.injEq,and_true]
    funext i
    by_cases h : i = 38 <;> simp [setSlot,h]
  · rfl

def snapshot (q : Start) (s : Stamp) :=
  (q.aux 37).isNone &&
    match q.aux 38 with
    | none => s.denied == 0 && [40,41,42,43].all (hole q)
    | some (.record 3 []) => s.denied != 0 && receipts q
    | _ => false

def clock (q : Start) (elapsed closes : Nat) : Option Stamp := do
  let some (Raw.Full.Value.node (.number n .U64) []) := (store q).locals[22]? | none
  let s ← recover n.toNat (q.data.host.world.history.length - closes) (q.ctrl.ticks - elapsed)
  guard (sharedFrame q && poll q s.count && q.ctrl.ticks == s.ticks + elapsed &&
    q.data.host.world.history.length == s.history + closes)
  return s

def atCopy (q : Start) : Option Stamp := do
  let s ← clock q 0 0
  guard (sharedCopy q && atLoop q 10 s.ticks && snapshot q s)
  return s

theorem clocked {elapsed closes : Nat} (ok : clock q elapsed closes = some s) :
    s.valid ∧ sharedFrame q = true ∧ poll q s.count = true ∧
    q.ctrl.ticks = s.ticks + elapsed ∧ q.data.host.world.history.length = s.history + closes := by
  unfold clock at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,stamp,_,⟨⟨⟨frame,count⟩,ticks⟩,history⟩,rfl⟩ := ok
  exact ⟨(recovered stamp).1,frame,count,ticks,history⟩

theorem owned (frame : sharedFrame q = true) (live : snapshot q s = true)
    (apart : Separate q) : q.aux = s.frame.slots := by
  obtain ⟨left,live⟩ := Bool.and_eq_true_iff.mp live
  have left := Option.isNone_iff_eq_none.mp left
  split at live <;> try contradiction
  · rename_i right
    have denied := (Bool.and_eq_true_iff.mp live).1
    rw [Stamp.frame,if_pos denied]
    obtain ⟨mu,atom,_⟩ := roots frame
    funext i
    by_cases a : i = 12
    · subst i; exact mu
    by_cases b : i = 17
    · subst i; exact atom
    by_cases c : i = 37
    · subst i; exact left
    by_cases d : i = 38
    · subst i; exact right
    rw [cleared frame apart _ a b c d]
    simp [Post.source,Mutex.Accept.fixed,EchoShared.install,setSlot,Mutex.prior,a,b]
  · rename_i right
    have denied : ¬ s.denied == 0 := by
      have ne := (Bool.and_eq_true_iff.mp live).1
      simpa using ne
    rw [Stamp.frame,if_neg denied]
    exact exactSlots (j := none) frame apart left right

theorem copyFrame (ok : atCopy q = some s) (apart : Separate q) :
    s.valid ∧ q.aux = s.frame.slots ∧ q.ctrl.ticks = s.ticks ∧
      q.data.host.world.history.length = s.history ∧ sharedCopy q = true ∧
      poll q s.count = true := by
  simp only [atCopy,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,clock,_,⟨⟨copy,_⟩,live⟩,rfl⟩ := ok
  obtain ⟨valid,frame,polls,ticks,history⟩ := clocked clock
  exact ⟨valid,owned frame live apart,ticks,history,copy,polls⟩

#print axioms Stamp.available
#print axioms Stamp.unowned
#print axioms Stamp.retained
#print axioms clocked
#print axioms owned
#print axioms copyFrame
end Cycle
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
