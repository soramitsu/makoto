import HandlerTrace
import HandlerMemory

/-! The final two address calculations and call on the measured closure's
assertion edge supply the private handler inputs. The caller has a live
176-byte frame, with FP at SP+160 and the first 608 bytes below SP
reserved for the panic path. -/
namespace NiuePay.HandlerClosed
open Relocated
set_option autoImplicit false

def failure (base sp : Int) (r : CounterTrace.Regs) : Option (Int × Int × Int × Int) := do
  let a := HandlerTrace.fetch 0x34d8
  let b := HandlerTrace.fetch 0x34dc
  let c := HandlerTrace.fetch 0x34e0
  guard (a / 2^22 = 0x344 ∧ a % 1024 = 29*32)
  guard (b / 2^22 = 0x344 ∧ b % 1024 = 29*32+1)
  guard (kind c = .call)
  let fp := r 29
  guard (fp = sp+160)
  return (fp - ↑(a / 1024 % 4096), fp - ↑(b / 1024 % 4096),
          address (base+0x34e0) c, base+0x34e4)

def args (base sp : Int) (r : CounterTrace.Regs) :=
  let s := HandlerTrace.entry
  let regs := HandlerTrace.regs base sp r s
  (regs 0, regs 1, base+s.pc, regs 30)

theorem linked :
    HandlerTrace.fetch 0x34d8 = 0xd10103a0 ∧
    HandlerTrace.fetch 0x34dc = 0xd100c3a1 ∧
    HandlerTrace.fetch 0x34e0 = 0x940109a6 := by decide

theorem enter (m : Mapping) (sp : Int) (r : CounterTrace.Regs) (fp : r 29 = sp+160) :
    failure m.base sp r = some (args m.base sp r) := by
  have dest : address 0x34e0 0x940109a6 = 0x45b78 := by decide
  have tag : kind 0x940109a6 = .call := by decide
  have x : sp+160-64 = sp+96 := by omega
  have y : sp+160-48 = sp+112 := by omega
  have actual : args m.base sp r = (sp+96, sp+112, m.base+0x45b78, m.base+0x34e4) := by rfl
  simp [guard, failure, linked.1, linked.2.1, linked.2.2, actual, tag, move, dest, fp, x, y]

def run (m : Mapping) (sp tls : Int) (v : BitVec 64) (r : CounterTrace.Regs) :
    Option CounterTrace.State := do
  let inputs ← failure m.base sp r
  guard (inputs = args m.base sp r)
  HandlerTrace.run m.base sp tls v r

/-- Every feasible failure handoff reaches one of the two specified
calls, with a disjoint, aligned counter/descriptor and stack trace. -/
theorem checked (m : Mapping) (sp tls : Int) (v : BitVec 64) (r : CounterTrace.Regs)
    (fp : r 29 = sp+160) (layout : HandlerMemory.Layout m (sp-608) tls) :
    HandlerMemory.sections HandlerMemory.image = true ∧
    HandlerMemory.binding HandlerMemory.image = true ∧
    ∃ s, run m sp tls v r = some s ∧ CounterTrace.result m.base (sp-608) tls v s ∧
      HandlerMemory.Safe m (sp-608) tls s ∧ s.regs 18 = r 18 := by
  have h := layout.aligned
  have aligned : sp % 16 = 0 := by omega
  obtain ⟨s, step, result, saved⟩ := HandlerTrace.exits m.base sp tls v r aligned
  refine ⟨HandlerMemory.linked.1, HandlerMemory.linked.2, s, ?_, result,
          HandlerMemory.safe layout result, saved⟩
  simp [guard, run, enter m sp r fp, step]

theorem reject (m : Mapping) (sp tls : Int) (v : BitVec 64) (r : CounterTrace.Regs)
    (fp : r 29 ≠ sp+160) : run m sp tls v r = none := by
  have tag : kind 0x940109a6 = .call := by decide
  simp [guard, run, failure, fp, linked.1, linked.2.1, linked.2.2, tag, Alternative.failure]

#print axioms linked
#print axioms enter
#print axioms checked
#print axioms reject
end NiuePay.HandlerClosed

