import HostCellRelayStreams

/-! Walk the actual ordinary parent instructions until the clock
    stops or the first copy is reached. Every accepted walk yields
    the same sites, stores and controls as the checked path replay. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor.Entry.Transcript (agrees later unused)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Mutex.Chain} {f : Func} {q u v : Start}
    {xs : List Nat} {n : Nat} {o : Heap.Oracle} {rs : Race.Tape}

def walk (p : Schema.Program) (f : Func) : Nat → Start → Option (List Nat × Start)
  | 0,_ => none
  | n+1,q => do
    if spent Raw.machine root.budget q.ctrl || sharedCopy q then return ([],q)
    let i := place Raw.machine q.ctrl.live.stack
    let v ← runPath p f [i] q
    let (is,t) ← walk p f n v
    return (i::is,t)

theorem prepend {i : Nat} (one : runPath p f [i] q = some u)
    (later : runPath p f xs u = some v) : runPath p f (i::xs) q = some v := by
  rw [runPath,runPathAt] at one ⊢
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at one ⊢
  obtain ⟨_,ok,one⟩ := one
  refine ⟨(),ok,?_⟩
  split at one <;> try contradiction
  rename_i d did
  simp only [Option.bind_eq_some_iff,Calls.guarded,runPathAt,Option.some.injEq] at one
  obtain ⟨_,valid,_,keep,rfl⟩ := one
  exact Option.bind_eq_some_iff.mpr ⟨(),Calls.guarded.mpr valid,
    Option.bind_eq_some_iff.mpr ⟨(),Calls.guarded.mpr keep,later⟩⟩

theorem walked (path : walk p f n q = some (xs,u)) :
    xs.length < n ∧ runPath p f xs q = some u ∧
    (spent Raw.machine root.budget u.ctrl = true ∨ sharedCopy u = true) := by
  induction n generalizing q xs with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at path
    split at path
    · rename_i last
      cases path
      exact ⟨Nat.zero_lt_succ _,rfl,Bool.or_eq_true_iff.mp last⟩
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.exists,Prod.mk.injEq] at path
    obtain ⟨_,_,v,go,rest,t,remaining,rfl,rfl⟩ := path
    obtain ⟨len,moved,halt⟩ := ih remaining
    exact ⟨Nat.succ_lt_succ len,prepend go moved,halt⟩

theorem executed (ready : Mutex.Ready p s)
    (path : walk p f n (later (s.success grant) rs) = some (xs,u))
    (free : Mutex.Accept.vacant (s.success grant).data = true) :
    let start := later (s.success grant) rs
    Route p f o xs start u ∧ Separate u ∧ u.aux = Mutex.Accept.fixed ∧
    u.data.next = 2 ∧ u.data.stock = start.data.stock := by
  intro start
  have frame : start.aux = Mutex.Accept.fixed := (ready.first.complete grant s.ctrl s.next s.yes).2
  have cursor : start.data.next = 2 := (ready.first.complete grant s.ctrl s.next s.yes).1
  have route := traced frame (separate frame free) (walked path).2.1 o
  obtain ⟨_,after,slots,count,stock⟩ := route.result
  exact ⟨route,after,slots.trans frame,count.trans cursor,stock⟩

#print axioms prepend
#print axioms walked
#print axioms executed
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
