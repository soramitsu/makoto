import LifetimeFailureCleanup
import LifetimeFailureExit

/-!
Failure cut to caller error branch. The preconditions describe the
partially initialized reservation frame before it publishes the error.
Release exactly the acquired prefix, reload the four pairs, return to
the saved continuation, and take the outer error edge with both error
words and the original ledger still present.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime.Failure
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1600000
set_option format.width 200

attribute [local irreducible] cleanup leave Bridge.Edges.reserve

private def resume (pc : Word) (dropped : Option (Return × List Word)) :
    Option (Bridge.Exit.Return × List Word) := do
  let (z,ps) ← dropped
  if z.pc = pc then
    let r ← leave z.cpu.x z.cpu.mem
    return (r,ps)
  else none

def execute (slide : Word) (f : Primitive) (y : Regs) (m : Memory) (lo hi : Word) :=
  resume (slide + 0x1000074c0) (cleanup slide f y m lo hi)

private theorem resumed {pc : Word} {dropped : Option (Return × List Word)}
    {z : Return} {ps : List Word} {r : Bridge.Exit.Return}
    (done : dropped = some (z,ps)) (back : z.pc = pc) (ret : leave z.cpu.x z.cpu.mem = some r) :
    resume pc dropped = some (r,ps) := by
  rw [resume,done]
  simp only [Option.bind_eq_bind,Option.bind_some,back,if_true,ret]
  rfl

variable {y : Regs} {m : Memory} {v : Vectors} {b : Bases} {k : Nat}
  {slide : Word} {f : Primitive} {s : Totals}

theorem failed (h : Partial y m v b k) (lo hi : Word)
    (free : External f (y 31) ((List.range k).map b)) (aligned : slide.toNat % 4096 = 0)
    (x : Regs) (saved : ∀ i, i < 8 →
      read64 m (offset (y 31) (224+8*i)) = some (x (savedReg i)))
    (rep : RecordMemory.Represents m (Bridge.record (offset (y 31) 288)) s) :
    ∃ r ps, execute slide f y m lo hi = some (r,ps) ∧ ps = (List.range k).map b ∧
      ps.Nodup ∧ consume (owned v b) ps = some [] ∧
      r.regs 31 = offset (y 31) 288 ∧ r.pc = x 30 ∧
      (∀ i, i < 8 → r.regs (savedReg i) = x (savedReg i)) ∧
      Bridge.Edges.reserve r.mem (r.regs 31) = some 270 ∧
      read64 r.mem (offset (y 31) 712) = some lo ∧ read64 r.mem (offset (y 31) 720) = some hi ∧
      RecordMemory.Represents r.mem (Bridge.record (r.regs 31)) s := by
  obtain ⟨z,done,once,empty,back,sp,same⟩ := cleaned h lo hi free aligned
  have loads (i : Nat) (ok : i < 8) :
      read64 z.cpu.mem (offset (z.cpu.x 31) (224+8*i)) = some (x (savedReg i)) := by
    rw [sp]
    exact (before h same (by omega)).trans (saved i ok)
  obtain ⟨r,ret,top,pc,regs,mem⟩ := restored z.cpu.x x z.cpu.mem loads
  rw [sp] at top
  refine ⟨r,_,resumed done back ret,rfl,once,empty,top,pc,regs,?_⟩
  rw [mem,top]
  obtain ⟨edge,a,b'⟩ := error h same
  exact ⟨edge,a,b',balance h same rep⟩

#print axioms failed
end NiuePay.A64.Deferred.Capture.Projection.Lifetime.Failure
