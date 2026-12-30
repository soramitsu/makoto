import HostPayloadDecision
import HostCellEntryBounded

/-! Run the inventory check on the state reached by the original
    Core prelude. The task allowance is what remains of the caller's
    bound after this prelude. No external task table is accepted. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Bounded.Reclaim
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule
open Tasks.Selection.Terminal.Search
open Mutex.Accept.Joined (Path)
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs}
    {a : HostBox.Request obs} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {bs : List UInt8} {t : Store}
    {rest : Driver obs} {test : Raw.Full.Value → Bool}
    {answers : Responses obs} {out : PoolState obs}
    {view : SharedHeap.Schedule.View (Node obs) Raw.Full.Value} {read : Tasks.Cell Raw.Full.Value → List Nat}
    {refs : List Nat} {heap : SharedHeap.State}

def check (bs : List UInt8) (a : HostBox.Request obs) (rest : Driver obs)
    (answers : Responses obs) (view : SharedHeap.Schedule.View (Node obs) Raw.Full.Value)
    (read : Tasks.Cell Raw.Full.Value → List Nat) (refs : List Nat)
    (test : Raw.Full.Value → Bool) (n : Nat) := do
  let p ← EchoLock.decode bs
  guard (decide (0 < a.budget.depth))
  let f ← p.fns[a.fid]?
  let c ← Raw.beginAt Raw.machine p a.fid
  let t ← Calls.prepare p f a.args
  let (k,q) ← measured p f a a.fuel c (HostBox.start a f t)
  return decide (k ≤ n) && Payload.Inventory.review (machine p a.budget a.oracle rest)
    answers view read refs test (n-k) (Tasks.initial a.fid q)

theorem unpack (dec : Raw.decodeAll bs = some p)
    (ran : check bs a rest answers view read refs test n = some true) :
    ∃ f c t q k, Opening p a q f c t ∧
      measured p f a a.fuel c (HostBox.start a f t) = some (k,q) ∧ k ≤ n ∧
      Payload.Inventory.review (machine p a.budget a.oracle rest)
        answers view read refs test (n-k) (Tasks.initial a.fid q) = true := by
  simp only [check,EchoLock.decodeExact,dec,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Calls.guarded,
    Bool.and_eq_true,decide_eq_true_eq] at ran
  obtain ⟨_,depth,g,slot,z,first,u,init,⟨j,r⟩,hit,le,accepted⟩ := ran
  exact ⟨g,z,u,r,j,⟨depth,slot,first,init,exactSearch.mp (found hit).2.2⟩,hit,le,accepted⟩

theorem forget {m : Tasks.Machine (Node obs) Raw.Full.Value Raw.Full.Fault}
    (ok : Tasks.Bound.finishes m (fun v => test v = true ∧ refs.Perm (view.result v)) n out) :
    Tasks.Bound.finishes m (fun v => test v = true) n out := by
  induction n generalizing out with
  | zero => cases out <;> first | contradiction | exact ok.1
  | succ n ih =>
    cases out with
    | fault => contradiction
    | exit => exact ok.1
    | running => exact ⟨ok.1,fun _ step => ih (ok.2 _ step)⟩

#print axioms unpack
#print axioms forget
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Bounded.Reclaim
