import HostCellEntryRecorded

/-! The entire constructor node is determined by the observed replies
    and the unused tape. Also recover the exact number of preceding
    ordinary transitions on the replacement tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Transcript
variable {rs : Machine.Tape obs} {r : Report obs}

def transfer (a : HostBox.Request obs) (o : Heap.Oracle) (rs : Machine.Tape obs) :=
  adjust a rs o a.next a.fuel

theorem replayNode (ok : capture p a = some r) (hits : r.result = none)
    (same : agrees rs r.log) (tail : unused rs r.log = unused a.tape r.log)
    (o : Heap.Oracle) :
    enter p (transfer a o rs) = enter p (transfer a o a.tape) := by
  obtain ⟨_,_,room,f,c,t,_,run⟩ := captured ok
  have left := run rs same o a.next a.fuel
  have right := run a.tape (originalTape ok) o a.next a.fuel
  simp only [Verdict,Nat.not_lt_of_le room,ite_false,Matches,hits] at left right
  rw [tail] at left
  exact left.1.trans right.1.symm

theorem arrival (ok : capture p a = some r) (hits : r.result = none)
    (same : agrees rs r.log) (o : Heap.Oracle) (n : Nat) :
    arrivesAt p (transfer a o rs) n ↔ r.length ≤ n := by
  obtain ⟨_,_,_,f,c,t,_,run⟩ := captured ok
  have checked := run rs same o a.next n
  change (∃ q, enter p (adjust a rs o a.next n) = some q) ↔ _
  by_cases early : n < r.length
  · simp only [Verdict,early,ite_true,Cut] at checked
    simp [checked.1,Nat.not_le_of_lt early]
  · simp only [Verdict,early,ite_false,Matches,hits] at checked
    exact iff_of_true ⟨_,checked.1⟩ (Nat.le_of_not_gt early)

theorem beforeNode (ok : capture p a = some r) (hits : r.result = none)
    (same : agrees rs r.log) (opened : Opening p (transfer a o rs) q f c t) :
    Live Raw.machine (engine obs o) p f a.budget (r.length-1) c
      (HostBox.start (transfer a o rs) f t) q.ctrl q.data := by
  obtain ⟨_,k,lt,live⟩ := opened.arrived
  have eq := fun n => (arrival ok hits same o n).symm.trans (exactFuel opened lt live).1
  have le := (eq (k+1)).mpr (Nat.lt_succ_self k)
  have gt := (eq r.length).mp (Nat.le_refl _)
  rw [show r.length - 1 = k by omega]
  exact live

#print axioms replayNode
#print axioms arrival
#print axioms beforeNode
end Transcript
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
