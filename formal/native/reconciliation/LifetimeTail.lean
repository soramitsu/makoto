import LifetimeCalls

/-!
The eighth capacity selects between two exits. With no storage the
encoded RET returns directly. Otherwise the branch to free runs after
the pop, so the external routine sees the original return address and
the caller's SP. Only the caller frame remains live at that point.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1600000
set_option format.width 200

attribute [local irreducible] inspect transfer Image.branch Stack.epilogue Stack.restore
  Bridge.Exit.leave

private def send (slide : Word) (f : Primitive) (y : Regs) (m : Memory)
    (site : Option (Word × Word)) : Option (Return × List Word) := do
  let (target,lr) ← site
  if lr = y 30 then
    let (z,p) ← transfer slide target f ⟨y,m⟩
    return (z,[p])
  else none

private theorem sent {slide target p : Word} {f : Primitive} {y : Regs} {m : Memory}
    {site : Option (Word × Word)} {z : Return}
    (dest : site = some (target,y 30))
    (ok : transfer slide target f ⟨y,m⟩ = some (z,p)) :
    send slide f y m site = some (z,[p]) := by
  rw [send,dest]
  simp only [Option.bind_eq_bind,Option.bind_some,if_true,ok]
  rfl

attribute [local irreducible] send

def finish (slide : Word) (f : Primitive) (u : CPU) : Option (Return × List Word) := do
  let (t,active) ← inspect 7 u
  if active then
    let y ← Stack.epilogue ((Image.words.drop 35).take 2) t.x t.mem
    send slide f y t.mem (Image.branch slide (y 30))
  else
    let r ← Bridge.Exit.leave (Image.words.drop 38) t.x t.mem
    return (⟨⟨r.regs,r.mem⟩,r.pc⟩,[])

structure Returned (x : Regs) (m : Memory) (z : Return) : Prop where
  pc : z.pc = x 30
  bank : Bank x z.cpu.x
  kept : Same (x 31) m z.cpu.mem

variable {x : Regs} {m : Memory} {v : Vectors} {b : Bases} {u t : CPU}
  {f : Primitive} {slide : Word}

theorem popped (h : Input x m v b) (live : Live x m 7 u) (a : Field u t v b 7) :
    ∃ y, Stack.restore t.x t.mem = some y ∧ y 0 = t.x 0 ∧ Bank x y ∧ y 30 = x 30 := by
  have inv := a.skip live
  obtain ⟨y,ran,arg,regs⟩ := Stack.reloaded h.room inv.sp inv.bank inv.saves
  exact ⟨y,ran,arg,fun i hi => regs i (by omega) (by omega),regs 30 (by decide) (by decide)⟩

theorem tail (free : External f (x 31) (owned v b)) (a : Field u t v b 7)
    (live : Live x m 7 u) (nz : (v 7).cap ≠ 0) {y : Regs}
    (arg : y 0 = t.x 0) (bank : Bank x y) (lr : y 30 = x 30) :
    Effect (x 31) ⟨y,t.mem⟩ (f ⟨y,t.mem⟩) ∧ Returned x m (f ⟨y,t.mem⟩) := by
  let call : CPU := ⟨y,t.mem⟩
  have sp := bank 31 (.inr rfl)
  have valid : call.x 0 ∈ owned v b := by
    change y 0 ∈ _
    rw [arg]
    exact a.member (by decide) nz
  have ok := free.returns call valid (free.nonnull _ valid) (.inr sp)
  refine ⟨ok,ok.ret.trans lr,fun i hi => (ok.regs i hi).trans (bank i hi),?_⟩
  intro q lo hi
  have lo' : (call.x 31).toNat ≤ q.toNat := by
    change (y 31).toNat ≤ q.toNat
    rw [sp]
    exact lo
  exact (ok.memory q lo' hi).trans ((a.skip live).kept q lo hi)

theorem finished (h : Input x m v b) (inv : Live x m 7 u)
    (free : External f (x 31) (owned v b)) (aligned : slide.toNat % 4096 = 0) :
    ∃ z, finish slide f u = some (z,owners v b [7]) ∧ Returned x m z := by
  obtain ⟨t,read,a⟩ := checked h inv (by decide)
  obtain ⟨y,pop,arg,bank,lr⟩ := popped h inv a
  rw [finish,read,step]
  by_cases eq : (v 7).cap = 0
  · refine ⟨⟨⟨y,t.mem⟩,y 30⟩,?_,lr,bank,(a.skip inv).kept⟩
    simp [eq,Stack.direct,pop,owners]
  · obtain ⟨ok,returned⟩ := tail free a inv eq arg bank lr
    refine ⟨_,?_,returned⟩
    simp only [Option.bind_eq_bind,Option.bind_some,decide_eq_true eq,if_true,if_neg eq,
      (Stack.exits _ _).1,pop]
    have call := sent (Image.tail slide (y 30)) (transferred aligned ok)
    have ptr : (CPU.mk y t.mem).x 0 = b 7 := arg.trans (a.ptr eq)
    rw [ptr] at call
    exact call

#print axioms popped
#print axioms tail
#print axioms finished
end NiuePay.A64.Deferred.Capture.Projection.Lifetime
