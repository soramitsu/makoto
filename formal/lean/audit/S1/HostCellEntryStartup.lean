import HostCellEntryLimits

/-! At the reviewed depth, Echo needs 29 evaluator steps and a
    program allowance of 27 on a failed listen. Success needs 32
    and 29 respectively. The two clocks may be varied independently. -/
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

def allowance (fd : Int) : Nat := if fd < 0 then 27 else 29

theorem startup (ok : listen bs fd = some (p,x)) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧
    (∀ tail, ∃ rs : Machine.Tape emptyObs, agrees rs x.log ∧ unused rs x.log = tail) ∧
    ∀ rs, agrees rs x.log → ∀ o i n m,
    ∃ f c t, Boot p (trial fd) f c t ∧
      let a := adjust (trial fd) rs o i n
      let u := recap a m
      let last := finishAt x rs i (HostBox.start u f t).stock
      if turns fd ≤ n ∧ allowance fd ≤ m then
        if fd < 0 then
          enter p u = none ∧ view (HostReserve.entry bs u) = some (x.ctrl,last,number 1 .U8)
        else
          enter p u = some ⟨x.ctrl,last,fun _ => none⟩ ∧ HostReserve.entry bs u = .rejected .invalid 12 29
      else Cut (enter p u) (HostReserve.entry bs u) := by
  have check := reviewed ok
  have parsed := check.decoded
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at parsed
  obtain ⟨prog,dec,report,seen,hp,hx⟩ := parsed
  subst prog report
  rw [EchoLock.decodeExact] at dec
  refine ⟨Raw.uniqueAt dec,suffix (captured seen).1,?_⟩
  intro rs same o i n m
  obtain ⟨f,c,t,boot,h⟩ := both seen same o i n m
  refine ⟨f,c,t,boot,?_⟩
  have cost : required x = allowance fd := by
    rw [required,check.clock,check.status]
    by_cases neg : fd < 0 <;> simp [ticks,expected,allowance,neg]
  simp only [HostReserve.entry,dec,finishAt]
  simp only [check.steps,cost,Limited] at h
  split at h
  · rename_i enough
    rw [if_pos enough]
    split
    · rename_i neg
      simp only [Matches,check.status,expected,neg,ite_true] at h
      exact h
    · rename_i pos
      simp only [Matches,check.status,expected,pos,ite_false,check.site (by omega),check.clock,ticks] at h
      exact h
  · rename_i short
    rw [if_neg short]
    exact h

#print axioms startup

end Transcript

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
