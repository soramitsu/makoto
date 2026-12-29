import HostCellJoinedDepth
import HostCellJoinedFinal
import HostCellRetireExit

/-! Require cleanup from the actual preceding state on every normal
    exit. A resource fault discards the computation and has no such
    postcondition. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision Race
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

variable {p : Schema.Program} {o : Heap.Oracle} {f : Func} {tape : Race.Tape}
    {s : Chain} {r : Table} {x : State} {n : Nat} {bs : List UInt8}
    {c : Ctrl} {m : World} {q : Start} {t : Store}

open Lifetime.Retire

theorem Fixed.finish {X : Type} {step : X → X → Prop} {a b z : X} {k : Nat}
    (h : Fixed step n a b) (later : Finishes step z k b) :
    Finishes step z (k+n) a := by
  induction h with
  | here => exact later
  | go only _ ih =>
    refine .move ⟨_,(only _).mpr rfl⟩ ?_
    intro _ move
    cases (only _).mp move
    exact ih later

def Retires (p : Schema.Program) (s : Chain) (o : Heap.Oracle) (f : Func)
    (tape : Race.Tape) (start : Phase) : Prop :=
  ∀ n y v, Path (Step p f o tape) start n y → Step p f o tape y (.jobs (.exit v)) →
    (o 0 && o 1) = false ∧ v = number 2 .U8 ∧ n + 1 = (if o 0 then 38 else 35) ∧
    ∃ pool, y = .jobs (.running pool) ∧ ∀ name : Nat → Nat,
      Cleared p s o name pool (if o 0 then s.sent o else s.first.sent o) (s.lastNode o)
        (if o 0 then .atomic else .mutex) (if o 0 then [name 1] else [])

theorem retires {start : Phase} (ready : Mutex.join p = some s)
    (first : Fixed (Step p f o tape) 32 start (.jobs (.running s.firstPool)))
    (bound : Finishes (Step p f o tape) (.jobs (Decision.verdict o)) (turns o)
      (.jobs (.running s.firstPool))) : Retires p s o f tape start := by
  intro n y v run final
  have stop : ∀ z, ¬ Step p f o tape (.jobs (.exit v)) z := by
    intro _ step
    cases step with
    | jobs move => cases move
  have agree := (terminal (residual (first.finish bound) (.more run final)).2).2.mp stop
  unfold Decision.verdict at agree
  split at agree <;> cases agree
  rename_i no
  have denied := Bool.eq_false_iff.mpr no
  obtain ⟨before,lastStep⟩ := finalPool (f := f) (tape := tape) (Mutex.joined ready) denied
  obtain ⟨length,eq⟩ := (first.append before).last lastStep stop run final
  refine ⟨denied,rfl,?_,_,eq,fun name => Lifetime.Retire.checked ready o denied name⟩
  rw [length]
  split <;> rfl

#print axioms retires

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
