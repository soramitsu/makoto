import HostCellEntryListen

/-! Connect the listener transcript to both entry points, including the
    ordinary result on failed listen and the exact remaining tape on the
    successful switch. These are statements about accepted transcripts.
    No assertion is made that every possible tape passes the recorder. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Transcript

variable {rs : Machine.Tape obs} {i : Nat} {stock : List Nat}
    {stack : Raw.Spine Raw.Window} {d : HostBox.Change obs}

open HostReserve.VC.Package.Echo.Parent (emptyObs grant inputsAt)

variable {fd : Int} {x : Report emptyObs}

def finishAt (x : Report emptyObs) (rs : Machine.Tape emptyObs) (i : Nat) (stock : List Nat) :=
  replace x.memory (unused rs x.log) i stock

def Listener (fd : Int) (x : Report emptyObs) (rs : Machine.Tape emptyObs) (i k : Nat)
    (stock : List Nat) (attempt : Option (Node emptyObs)) (out : Run emptyObs) : Prop :=
  if k < turns fd then Cut attempt out
  else if fd < 0 then
    attempt = none ∧ view out = some (x.ctrl,finishAt x rs i stock,number 1 .U8)
  else
    attempt = some ⟨x.ctrl,finishAt x rs i stock,fun _ => none⟩ ∧ out = .rejected .invalid 12 29

theorem listener (ok : listen bs fd = some (p,x)) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧ summary x.log = responses fd ∧ x.ctrl.ticks = ticks fd ∧
    (∀ tail, ∃ rs : Machine.Tape emptyObs, agrees rs x.log ∧ unused rs x.log = tail) ∧
    ∃ f c t, Boot p (trial fd) f c t ∧
      ∀ rs, agrees rs x.log → ∀ o i k,
        let u := adjust (trial fd) rs o i k
        let pool := (HostBox.start u f t).stock
        pool.length = k ∧ Listener fd x rs i k pool (enter p u) (HostReserve.entry bs u) := by
  have check := reviewed ok
  obtain ⟨wire,possible,f,c,t,boot,all⟩ := fromBytes check.decoded
  refine ⟨wire,check.replies,check.clock,possible,f,c,t,boot,?_⟩
  intro rs same o i k
  refine ⟨by simp [HostBox.start,HostBox.initial,adjust],?_⟩
  have h := all rs same o i k
  simp only [Verdict,check.steps] at h
  by_cases low : k < turns fd
  · simp only [Listener,low,ite_true]
    rw [if_pos low] at h
    exact h
  rw [if_neg low] at h
  by_cases neg : fd < 0
  · simp only [Listener,low,neg,ite_false,ite_true,finishAt]
    simp only [Matches,check.status,expected,neg,ite_true] at h
    exact h
  · simp only [Listener,low,neg,ite_false,finishAt]
    simp only [Matches,check.status,expected,neg,ite_false,check.site (by omega),check.clock,ticks] at h
    exact h

#print axioms listener

end Transcript

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
