import EchoWorkerOrder
import EchoRecordSafe

/-! Replaying the original callback over any ordered interleaving
    gives the two global totals, each saturated at the U64 maximum.
    Clamping the sent count to the received count never loses credit. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

abbrev clip (n : Nat) : Int := min (n : Int) 18446744073709551615
def tally (x y : Nat) := EchoLock.stats (clip x) (clip y)

def report (cell : Nat) (r : Record) : EchoLock.Request :=
  ⟨cell,EchoLock.Record.word r.received.length,EchoLock.Record.word r.acknowledged.length⟩

theorem clipped (n : Nat) : EchoLock.Record.Word (clip n) := by
  change decide (0 ≤ clip n ∧ clip n < 2^64) = true
  rw [decide_eq_true_eq]
  unfold clip
  omega

theorem small {n : Nat} (le : n ≤ 4096) : EchoLock.Record.Word n := by
  have eq : clip n = (n : Int) := by unfold clip; omega
  exact eq ▸ clipped n

theorem credit {x y : Nat} {r : Record}
    (limit : r.acknowledged.length ≤ x-y + r.received.length) (le : y ≤ x) :
    EchoLock.Record.recValue (clip x) (clip y) r.received.length r.acknowledged.length =
      tally (x + r.received.length) (y + r.acknowledged.length) := by
  have top : EchoLock.Record.top = 18446744073709551615 := by decide
  simp only [EchoLock.Record.recValue,top,tally,clip]
  congr 1 <;> omega

variable {p : Schema.Program} {f g : Func} {fp gp : EchoLock.Record.Spans}
    {b : Raw.Budget} {fuel x y : Nat} {rs : List Record}

theorem applyReports (shape : EchoLock.Record.Shape p f g fp gp)
    (depth : 2 ≤ b.depth) (steps : 26 ≤ b.steps) (time : 26 ≤ fuel)
    (cell : Nat) (le : y ≤ x) (funds : Funded (x-y) rs) :
    EchoLock.replay p b fuel (tally x y) (rs.map (report cell)) =
      .ok (tally (x + (rs.flatMap Record.received).length)
        (y + (rs.flatMap Record.acknowledged).length)) := by
  induction rs generalizing x y with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨fit,bound,tail⟩ := funds
    obtain ⟨_,recv,sent,_⟩ := fit
    have ran := (EchoLock.Record.changes (q := report cell r) shape rfl rfl
      (clipped x) (clipped y) (small recv) (small sent) depth steps time).1
    rw [credit bound le] at ran
    have next : y+r.acknowledged.length ≤ x+r.received.length := by omega
    have eq : x+r.received.length-(y+r.acknowledged.length) =
        x-y+r.received.length-r.acknowledged.length := by omega
    have rest := ih next (eq.symm ▸ tail)
    simp only [EchoLock.replay,List.map_cons,List.foldlM_cons,List.flatMap_cons,
      List.length_append,← Nat.add_assoc] at rest ⊢
    change EchoLock.run p b fuel (report cell r) (tally x y) = .ok _ at ran
    simp only [ran,Except.map,bind,Except.bind]
    exact rest

theorem Scheduled.replay (order : Scheduled p rs) (shape : EchoLock.Record.Shape p f g fp gp)
    (depth : 2 ≤ b.depth) (steps : 26 ≤ b.steps) (time : 26 ≤ fuel)
    (cell : Nat) :
    EchoLock.replay p b fuel (EchoLock.stats 0 0) (rs.map (report cell)) =
      .ok (tally (rs.flatMap Record.received).length (rs.flatMap Record.acknowledged).length) := by
  have run := applyReports shape depth steps time cell (Nat.le_refl 0) order.funded
  rw [Nat.zero_add,Nat.zero_add] at run
  exact run

#print axioms Scheduled.replay
end Makoto.S1.HostLive.StaticFlow.Worker
