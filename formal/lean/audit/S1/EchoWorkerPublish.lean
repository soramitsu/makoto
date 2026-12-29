import EchoWorkerTally
import EchoWorkerService

/-! The real mutex contains exactly the two saturated totals whenever
    the dispatcher consumes the workers' record streams in order. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def finalValue (rs : List Record) :=
  tally (rs.flatMap Record.received).length (rs.flatMap Record.acknowledged).length

theorem Interleaves.size {a b c : List Record} (order : Interleaves a b c) (field : Record → List Int) :
    (c.flatMap field).length = (a.flatMap field).length + (b.flatMap field).length := by
  induction order with
  | empty => rfl
  | left _ ih | right _ ih =>
    simp only [List.flatMap_cons,List.length_append]
    omega

theorem independent {a b c d : List Record} (abc : Interleaves a b c) (abd : Interleaves a b d) :
    finalValue c = finalValue d := by
  rw [finalValue,finalValue,abc.size,abc.size,abd.size,abd.size]

def Exact (p : Schema.Program) : Prop :=
  ∀ (rs : List Record), Scheduled p rs →
    ∀ (b : Budget) (fuel : Nat), 2 ≤ b.depth → 26 ≤ b.steps → 26 ≤ fuel →
    ∀ cell, EchoLock.replay p b fuel (EchoLock.stats 0 0) (rs.map (report cell)) = .ok (finalValue rs) ∧
      ∀ m model stmt start finish,
        EchoLock.Trace m model p b fuel stmt cell start (rs.map (report cell)) finish →
        start.cells.read cell = some ⟨.mutex,2,EchoLock.stats 0 0⟩ →
        Tasks.Reachable m (.running start) (.running finish) ∧
        (∀ j, j ≠ cell → finish.cells.read j = start.cells.read j) ∧
        finish.cells.read cell = some ⟨.mutex,2,finalValue rs⟩ ∧
        EchoLock.Updates p b fuel (EchoLock.stats 0 0) (rs.map (report cell)) (finalValue rs)

theorem exactTotals {p : Schema.Program} (valid : EchoLock.Record.recognized p = true) : Exact p := by
  obtain ⟨_,_,_,_,shape⟩ := EchoLock.Record.structural valid
  intro rs order b fuel depth steps time cell
  have replay := order.replay shape depth steps time cell
  refine ⟨replay,?_⟩
  intro m model stmt start finish trace initialCell
  obtain ⟨path,kept,value,stored,_,equation,updates⟩ := EchoLock.serial trace initialCell (EchoLock.statsFree (by decide))
  rw [replay] at equation
  cases equation
  exact ⟨path,kept,stored,updates⟩

theorem complete {bs : List UInt8} (ok : together bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ Service p ∧ Exact p := by
  obtain ⟨p,idp,proof⟩ := service ok
  simp only [together,EchoProgram.boundaries,Bool.and_eq_true] at ok
  have lock := ok.1.1.1.1.1.2
  obtain ⟨q,read,both⟩ := (Option.any_eq_true ..).mp lock
  rw [EchoLock.decodeExact] at read
  have same := (idp q).mp (represents read)
  subst q
  exact ⟨p,idp,proof,exactTotals (Bool.and_eq_true_iff.mp both).2⟩

#print axioms independent
#print axioms exactTotals
#print axioms complete
end Makoto.S1.HostLive.StaticFlow.Worker
