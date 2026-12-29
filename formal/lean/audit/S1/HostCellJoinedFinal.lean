import HostCellJoinedFixed

/-! The last running pool before the parent returns is pinned by
    the forced setup path. No extra scheduling step is needed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision Race
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

variable {p : Schema.Program} {o : Heap.Oracle} {f : Func} {tape : Race.Tape}
    {s : Chain} {r : Table} {x : State} {n : Nat} {bs : List UInt8}
    {c : Ctrl} {m : World} {q : Start} {t : Store}

open Nested.After.Minimum

theorem Fixed.remaining {X : Type} {step : X → X → Prop} {a b z : X}
    (h : Fixed step n a b) (long : Fixed step (n+1) a z) :
    ∀ y, step b y ↔ y = z := by
  induction h with
  | here =>
    cases long with
    | go first next =>
      cases next
      exact first
  | go only _ ih =>
    cases long with
    | go first next =>
      cases (only _).mp ((first _).mpr rfl)
      exact ih next

theorem forcedPath (before : Forced (Race.system p tape o) r n x) :
    Fixed (Step p f o tape) n (.jobs (.running r)) (.jobs x) := by
  induction before with
  | start => exact .here _
  | step _ only ih =>
    rw [Nat.add_comm]
    refine ih.append (.go ?_ (.here _))
    intro z
    constructor
    · intro step
      cases step with
      | jobs go => rw [(only _).mp go]
    · rintro rfl
      exact .jobs ((only _).mpr rfl)

def pending (s : Chain) (o : Heap.Oracle) := if o 0 then s.post o else s.first.pool o

theorem finalPool (h : Mutex.Ready p s) (no : (o 0 && o 1) = false) :
    let a := Step p f o tape
    Fixed a (if o 0 then 5 else 2) (.jobs (.running s.firstPool)) (.jobs (.running (pending s o))) ∧
    ∀ y, a (.jobs (.running (pending s o))) y ↔ y = .jobs (.exit (number 2 .U8)) := by
  let opts := Race.service p (Prefix.action p) tape
  have full := deniedSetup (service := opts) h no
  have before : Forced (Race.system p tape o) s.firstPool
      (if o 0 then 5 else 2) (.running (pending s o)) := by
    unfold pending
    split
    · exact (counterForced h (by assumption)).1
    · exact (mutexForced h).1
  rw [show (if o 0 then 6 else 3) = (if o 0 then 5 else 2) + 1 by split <;> rfl] at full
  exact ⟨forcedPath before,(forcedPath before).remaining (forcedPath full)⟩

#print axioms finalPool

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
