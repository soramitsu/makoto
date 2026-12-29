import HostCellEntryBounded

/-! Use search as a continuation for the ordinary VC generator.
    The transfer carries the reached frame with its real unread tape,
    constructor stock, data slots and current allocator cursor. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Bounded
open Schema Raw.Full Raw.Full.Goal
open Tasks.Selection.Terminal.Search
open Mutex.Accept.Joined (Path prepend)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs}
    {a : HostBox.Request obs} {q : Node obs} {n k j : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}
    {rest : Driver obs} {test : Raw.Full.Value → Bool} {x y : Phase obs}
    {out : PoolState obs}

open HostReserve.VC (actual snapshot attach boot)
variable {input : HostReserve.VC.Input} {answers : Responses obs}
    {o : Heap.Oracle} {rs : Machine.Tape obs}

def resumeCheck (p : Schema.Program) (input : HostReserve.VC.Input)
    (rest : Driver obs) (answers : Responses obs) (test : Raw.Full.Value → Bool)
    (n : Nat) : Dispatch.Rules.Continue :=
  fun z u => ∀ oracle, ∀ tape : Machine.Tape obs,
    judge (machine p input.budget oracle rest) answers test n
      (Tasks.initial input.fid ⟨z,attach u tape,fun _ => none⟩) = some true

theorem resumed (h : Opening p (actual input o rs) q f c t)
    (cover : Exact (machine p input.budget o rest) answers)
    (ready : resumeCheck p input rest answers test n q.ctrl (snapshot q.data)) :
    Tasks.Bound.finishes (machine p input.budget o rest)
      (fun v => test v = true) n (Tasks.initial input.fid q) := by
  have run := ready o q.data.host.tape
  have same : (⟨q.ctrl,attach (snapshot q.data) q.data.host.tape,fun _ => none⟩ : Node obs) = q := by
    rw [← funext h.arrived.1.blank]
    rfl
  rw [same] at run
  exact (Tasks.Selection.Terminal.Search.correct cover run).mp rfl

theorem combined (h : Opening p a q f c t)
    (done : Tasks.Bound.finishes (machine p a.budget a.oracle rest)
      (fun v => test v = true) n (Tasks.initial a.fid q)) :
    ∃ k, 0 < k ∧ k ≤ a.fuel ∧
      measured p f a a.fuel c (HostBox.start a f t) = some (k,q) ∧
      Finishes p f a rest test (k+n) (origin a f c t) := by
  obtain ⟨m,paid⟩ := counted (a := a) (exactSearch.mpr h.arrived)
  have range := found paid
  refine ⟨m,range.1,range.2.1,paid,(cut paid).mpr ⟨by omega,?_⟩⟩
  simpa only [Nat.add_sub_cancel_left] using done

#print axioms resumed
#print axioms combined
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Bounded
