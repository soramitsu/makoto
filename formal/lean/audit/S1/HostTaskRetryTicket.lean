import HostTaskRetryEntry
import HostCellRelayObserve

/-! Read exactly one accept at the current listener address.
    Check the host trace and the stored descriptor against one another.
    Keep the full successor so later attempts consume the unused tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q u : Start}
    {again : Bool} {x : Int} {o : Heap.Oracle} {n : Nat}


open Relay.Entry.Suffix (seen recorded)

def observe (p : Schema.Program) (depth : Nat) (q : Start) (again : Bool) :
    Option (Start × Int) := do
  let f ← p.fns[10]?
  let b := budget depth q again
  let (u,x) ← readAt b p f q again
  let [(a,r)] := seen b p f (path q again) q | none
  guard (a.call.op == .accept && r.status == x)
  return (u,x)

def sample (p : Schema.Program) (depth : Nat) (q : Start) : Option (Bool × Start × Int) :=
  if (Constructor.current q).isSome then none else
  match observe p depth q true with
  | some v => some (true,v)
  | none => (observe p depth q false).map fun v => (false,v)

theorem observed (ok : observe p n q again = some (u,x)) : Entry p n q again u x := by
  simp only [observe,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨f,slot,⟨v,y⟩,ran,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i a r log
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨_,⟨op,eq⟩,rfl,rfl⟩ := ok
  obtain ⟨head,steps,cost,count,localEq⟩ := actual ran
  obtain ⟨used,left⟩ := recorded steps
  rw [log] at used left
  exact ⟨head,⟨f,slot,steps⟩,cost,count,localEq,⟨a,op,by rw [used.1,eq]⟩,left⟩

theorem sampled (ok : sample p n q = some (again,u,x)) : Entry p n q again u x := by
  unfold sample at ok
  split at ok <;> try contradiction
  split at ok
  next got => cases ok; exact observed got
  next =>
    obtain ⟨v,got,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    exact observed got


#print axioms observed
#print axioms sampled
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener
