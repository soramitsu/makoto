import HostMixedShutdownGuardsCredit
import HostMixedShutdownWorkerScannerCases

/-! Record guard samples along the parser's real ordinary transitions.
    The invariant only asks for data on a taken loop branch. It makes
    no assumption about the availability of time at an endpoint. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Budget} {a : Advice}
    {i n k h j : Nat} {t : Tokens} {s : Watch} {op : Op}
    {c : Config Window} {cs : List Advice}
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
open Raw.Full Raw.Full.Goal

variable {m u v : Mem} {d : Config Window} {r : Watch}
open Continuous.Duration.SharedEntry.Walk (Scan.Nested.Trail)
open Continuous.Duration.SharedEntry.Walk.Scan (Room)
variable {w : Positive.Suspended} {g : Func} {e : Config Window} {z : Watch}

inductive Recorded (p : Schema.Program) (g : Func) (b : Budget)
    (start : Config Window) (data : Mem) (first : Watch) :
    Config Window → Mem → Watch → Prop
  | begin : Recorded p g b start data first start data first
  | extend {c d : Config Window} {m u : Mem} {s r : Watch} {a : Advice}
      (past : Recorded p g b start data first c m s)
      (actor : c.live.fid = 20)
      (hit : effectAt machine Continuous.eng p g m c.live.stack = .ok ⟨u,a,none⟩)
      (go : (step machine p b a c).status = .running)
      (same : (step machine p b a c).state = d)
      (seen : s.check p (erase machine c) m.calls.live.store a = some r) :
      Recorded p g b start data first d u r

def Samples (p : Schema.Program) (g : Func) (b : Budget) (w : Positive.Suspended)
    (first : Watch) : Prop :=
  ∀ {c m s}, Recorded p g b w.active.ctrl w.active.data.host first c m s →
    c.live.fid = 20 → ∀ {u a}, effectAt machine Continuous.eng p g m c.live.stack =
      .ok ⟨u,a,none⟩ → a.condition = true →
    ∀ {l fresh tail}, (erase machine c).live.stack = .loop l .head fresh::tail →
      ∃ prev rest n, s.here = prev::rest ∧
        read m.calls.live.store 20 l.site l.cond = some (.frame n) ∧
        prev.next (.frame n) = true

theorem Samples.check (obs : Samples p g b w z)
    (past : Recorded p g b w.active.ctrl w.active.data.host z c m s)
    (actor : c.live.fid = 20)
    (hit : effectAt machine Continuous.eng p g m c.live.stack = .ok ⟨u,a,none⟩) :
    ∃ r, s.check p (erase machine c) m.calls.live.store a = some r := by
  unfold Watch.check
  cases stack : (erase machine c).live.stack with
  | nil => exact ⟨_,rfl⟩
  | cons h tail =>
    cases h with
    | block xs =>
      cases xs with
      | nil => exact ⟨_,rfl⟩
      | cons x xs => simp only; split <;> exact ⟨_,rfl⟩
    | loop l phase fresh =>
      cases phase with
      | top | body => exact ⟨_,rfl⟩
      | head =>
        by_cases yes : a.condition = true
        · obtain ⟨prev,rest,n,top,slot,progress⟩ := obs past actor hit yes stack
          have fid : (erase machine c).live.fid = 20 := actor
          simp [yes,top,fid,slot,progress,guard]
        simp [yes]

#print axioms Samples.check
end Makoto.S1.Raw.EchoBudget.Guards
