import DeferredPreserve

/-!
Reconstruct the batch return registers from the CPU at the decoded
RET. Saved tags index the incoming register bank. The adapter retained
x19 through x28, set its FP to SP + 144 and linked the batch with BL.
Only x0, x1, SP and the saved registers are live in this projection.
-/
namespace NiuePay.A64.Deferred.Returning
open NiuePay.Batch
open DescriptorMemory (Regs)
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

private def incoming (y : Regs) (sp lr : Word) : Regs := fun r =>
  if r = 29 then sp + 144 else if r = 30 then lr else y r

def regs (y : Regs) (sp lr : Word) (out : Outcome Totals) : Regs := fun r =>
  if r = 0 then out.accepted else if r = 1 then BitVec.ofNat 64 out.code
  else if r = 31 then sp else if 19 ≤ r ∧ r ≤ 30 then incoming y sp lr r else 0

/-- The index in the saved tag chooses the value. The finish check
excludes a missing tag or a restore into the wrong register. -/
private def project (cpu : CPU) (y : Regs) (sp lr : Word) (out : Outcome Totals) : Regs := fun r =>
  if r = 0 then out.accepted else if r = 1 then BitVec.ofNat 64 out.code
  else if r = 31 then sp else if 19 ≤ r ∧ r ≤ 30 then
    match cpu.x r with
    | .saved k => incoming y sp lr k
    | _ => 0
  else 0

def restore (n : Lengths) (t : Totals) (read : Nat → Option Row)
    (y : Regs) (sp lr : Word) : Option Regs := do
  let p ← Output.lastPath n t read n.kind.toNat (Output.start t)
  let (k,cpu) ← Preserve.terminal n p.row 128 p.pc p.cpu
  let .ret ← code k | none
  let .done out ← finish n cpu | none
  if cpu.frame then none else some (project cpu y sp lr out)

variable {n : Lengths} {t : Totals} {out : Outcome Totals} {m : Bytes.Memory}
  {x : Bytes.Call} {v : Bytes.Slice} {read : Nat → Option Row}

theorem returned (opening : Bytes.Opening m x t)
    (actual : walk Linked.fast Linked.slow n t read n.kind.toNat (Linked.entry n t) = some out)
    (y : Regs) (sp lr : Word) :
    restore n t read y sp lr = some (regs y sp lr out) := by
  obtain ⟨p,k,cpu,last,_,trace,site,done,released,saved⟩ := Preserve.reached opening actual
  have bank : project cpu y sp lr out = regs y sp lr out := by
    funext r
    by_cases live : 19 ≤ r ∧ r ≤ 30
    · simp only [project, regs, if_pos live, saved r live.1 live.2]
    · simp only [project, regs, if_neg live]
  simp only [restore, last, trace, site, done, Option.bind_eq_bind, Option.bind_some,
    released, Bool.false_eq_true, if_false, bank]

theorem restored (view : Bytes.View m x v) (opening : Bytes.Opening m x t)
    (actual : Bytes.run Linked.entry Linked.fast Linked.slow m x t (fun _ => m) = some out)
    (y : Regs) (sp lr : Word) :
    restore (Bytes.lengths v.count) t (fun j => Bytes.fetch m x j) y sp lr =
      some (regs y sp lr out) := by
  apply returned opening
  simpa [Bytes.run, Bytes.lengthsEq view, Bytes.pointersEq view, Bytes.openingEq view opening]
    using actual

example (y : Regs) (sp lr : Word) (o : Outcome Totals) :
    let z := regs y sp lr o
    z 0 = o.accepted ∧ z 1 = BitVec.ofNat 64 o.code ∧
    z 19 = y 19 ∧ z 20 = y 20 ∧ z 21 = y 21 ∧ z 28 = y 28 ∧
    z 29 = sp+144 ∧ z 30 = lr ∧ z 31 = sp := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms returned
#print axioms restored
end NiuePay.A64.Deferred.Returning
