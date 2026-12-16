import LifetimeRun
import LifetimeFailurePrefix

/-!
Run the actual error publication and direct call with the header
base at scratch SP+8. Require the same SP and the scratch continuation
from the final RET or tail transfer before reloading any caller saves.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime.Failure
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1600000
set_option format.width 200

attribute [local irreducible] run publish dispatch mark

private def invoke (dest slide : Word) (f : Primitive) (y : Regs)
    (publication : Option Memory) (site : Option (Word × Word)) :
    Option (Return × List Word) := do
  let a ← publication
  let (target,lr) ← site
  if target = dest then run slide f (enter y lr) a else none

def cleanup (slide : Word) (f : Primitive) (y : Regs) (m : Memory) (lo hi : Word) :=
  invoke (slide + 0x10000180c) slide f y (publish (words.take 3) (y 0) lo hi m) (dispatch slide)

variable {y : Regs} {m : Memory} {v : Vectors} {b : Bases} {k : Nat}
  {slide : Word} {f : Primitive}

theorem routed (h : Partial y m v b k) (slide lo hi : Word) (f : Primitive) :
    cleanup slide f y m lo hi =
      run slide f (enter y (slide + 0x1000074c0)) (mark (y 31) lo hi m) := by
  have reach (dest lr : Word) (site : Option (Word × Word)) (a : Option Memory)
      (atSite : site = some (dest,lr)) (stored : a = some (mark (y 31) lo hi m)) :
      invoke dest slide f y a site = run slide f (enter y lr) (mark (y 31) lo hi m) := by
    rw [invoke,stored,atSite]
    simp only [Option.bind_eq_bind,Option.bind_some,if_true]
  have done := published (y 31) lo hi m
  rw [← h.dst] at done
  exact reach _ _ _ _ (linked slide) done

theorem cleaned (h : Partial y m v b k) (lo hi : Word)
    (free : External f (y 31) ((List.range k).map b)) (aligned : slide.toNat % 4096 = 0) :
    ∃ z, cleanup slide f y m lo hi = some (z,(List.range k).map b) ∧
      ((List.range k).map b).Nodup ∧ consume (owned v b) ((List.range k).map b) = some [] ∧
      z.pc = slide + 0x1000074c0 ∧ z.cpu.x 31 = y 31 ∧
      Same (y 31) (mark (y 31) lo hi m) z.cpu.mem := by
  have ids := held h
  rw [← ids] at free
  obtain ⟨z,done,ret⟩ := executed (prepared h lo hi (slide + 0x1000074c0)) free aligned
  rw [routed h,← ids]
  exact ⟨z,done,unique h.space,(exhausted _ _).mpr rfl,ret.pc,ret.bank 31 (.inr rfl),ret.kept⟩

theorem early (h : Partial y m v b k) {lo hi : Word} {post : Memory}
    (same : Same (y 31) (mark (y 31) lo hi m) post) {i : Nat} (bound : i < 704) :
    post (offset (y 31) i) = m (offset (y 31) i) := by
  refine Eq.trans (same _ ?_ ?_) (intact h.fit lo hi m bound)
  all_goals rw [position h (by omega)]; omega

theorem before (h : Partial y m v b k) {lo hi : Word} {post : Memory}
    (same : Same (y 31) (mark (y 31) lo hi m) post) {i : Nat} (bound : i + 8 ≤ 704) :
    read64 post (offset (y 31) i) = read64 m (offset (y 31) i) := by
  have byte (j : Nat) (hj : j < 8) :
      post (offset (offset (y 31) i) j) = m (offset (offset (y 31) i) j) := by
    rw [show offset (offset (y 31) i) j = offset (y 31) (i+j) by
      simp [offset,BitVec.add_assoc,BitVec.ofNat_add]]
    exact early h same (by omega)
  simp only [read64,byte 0 (by decide),byte 1 (by decide),byte 2 (by decide),byte 3 (by decide),
    byte 4 (by decide),byte 5 (by decide),byte 6 (by decide),byte 7 (by decide)]

theorem error (h : Partial y m v b k) {lo hi : Word} {post : Memory}
    (same : Same (y 31) (mark (y 31) lo hi m) post) :
    Bridge.Edges.reserve post (offset (y 31) 288) = some 270 ∧
    read64 post (offset (y 31) 712) = some lo ∧ read64 post (offset (y 31) 720) = some hi := by
  have flag : read64 post (Bridge.receipt (offset (y 31) 288)) = some (-1) := by
    rw [destination,word h same (i := 704) (by decide)]
    exact (marked h.fit lo hi m).1
  refine ⟨(Bridge.Edges.flag flag).mpr (by decide),?_⟩
  rw [word h same (i := 712) (by decide),word h same (i := 720) (by decide)]
  exact (marked h.fit lo hi m).2

theorem balance (h : Partial y m v b k) {lo hi : Word} {post : Memory} {s : Totals}
    (same : Same (y 31) (mark (y 31) lo hi m) post)
    (rep : RecordMemory.Represents m (Bridge.record (offset (y 31) 288)) s) :
    RecordMemory.Represents post (Bridge.record (offset (y 31) 288)) s := by
  refine ⟨rep.toValid,?_⟩
  intro i hi'
  rw [← rep.bytes i hi']
  have addr : offset (Bridge.record (offset (y 31) 288)) i = offset (y 31) (416+i) := by
    simp [Bridge.record,offset,BitVec.add_assoc,BitVec.ofNat_add]
  rw [addr]
  exact early h same (by omega)

#print axioms routed
#print axioms cleaned
#print axioms early
#print axioms before
#print axioms error
#print axioms balance
end NiuePay.A64.Deferred.Capture.Projection.Lifetime.Failure
