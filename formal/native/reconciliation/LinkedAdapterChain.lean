import LinkedAdapterView
import LinkedGuard

/-!
Connect the measured closure BL, adapter range guard, frame setup and
batch BL. The input at each block is the same caller-visible image. The
driver installs the preceding 96 ledger bytes separately. The only
descriptor data used by an invocation is what it reads from memory.
-/
namespace NiuePay.A64.Residual.Adapter
open NiuePay.Batch Bytes
open Driver (blockStart blockEnd)
open CallerInput.A64
open CallerInput.A64.AdaptiveCaller (first panic)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

def selected (lo : Word) : Option ClosureCalls.Call := do
  let calls ← ClosureCalls.decode Mach.closureWords first panic
  calls[lo.toNat / 65535]?

def target (slide : Word) := Mach.adapterWords[71]?.bind fun w =>
  AdapterCall.bl w (slide + (AdapterCall.start + 71*4))

def link (slide : Word) := slide + (AdapterCall.start + 72*4)

theorem branch (slide : Word) : target slide = some (slide + AdapterCall.batch, link slide) := by
  rw [target, Fetch.endpoints.2.2.2.2.1]
  exact (AdapterCall.binding slide).2.2.1

def fromCall (x : Regs) (m : Memory) (b : Bases) (data : Data) (slide : Word)
    (c : ClosureCalls.Call) :=
  part (Guard.ready (Guard.entered x c slide) 1000000) m b data (link slide)

/-- Only scheduled inputs are reachable. Unavailable indices have no
readable memory. handoffAt proves every scheduled supply is the actual
result of the guard, descriptor interpreter and both linked branches. -/
def supply (x : Regs) (m : Memory) (b : Bases) (data : Data) (slide : Word) : Driver.Supply :=
  fun lo _ => ((selected lo).map (fromCall x m b data slide)).getD
    ⟨fun _ => none, fun _ => 0, 0, 0, inputs x b, data⟩

variable {x : Regs} {m : Memory} {b : Bases} {data : Data}

private theorem selectAt {calls : List ClosureCalls.Call}
    (decoded : ClosureCalls.decode Mach.closureWords first panic = some calls)
    (count : calls.length = 16) (i : Nat) (index : i < 16) :
    ∃ c ∈ calls, selected (blockStart i) = some c ∧ c.lo = blockStart i ∧ c.hi = blockEnd i := by
  have pos : i < calls.length := by omega
  have eq := Fetch.plan.2
  rw [decoded, Option.map_some, Option.some.injEq] at eq
  have one := congrArg (fun cs : List (Word × Word) => cs[i]?) eq
  simp only [List.getElem?_map, List.getElem?_range index, List.getElem?_eq_getElem pos,
    Option.map_some, Option.some.injEq] at one
  refine ⟨calls[i], List.getElem_mem pos, ?_, (Prod.mk.inj one).1, (Prod.mk.inj one).2⟩
  simp only [selected, decoded, Option.bind_eq_bind, Option.bind_some, (Driver.schedule i index).1,
    Nat.mul_div_cancel i (by decide : 0 < 65535), List.getElem?_eq_getElem pos]

theorem handoffAt (layout : Layout m (x 31) (x 20) 1000000 b data)
    (slide : Word) (i : Nat) (index : i < 16) :
    ∃ c, selected (blockStart i) = some c ∧
      let y := Guard.ready (Guard.entered x c slide) 1000000
      Incoming y (x 31) (x 20) (blockStart i) (blockEnd i) ∧
      (ClosureCalls.jump Mach.closureWords first slide c.site =
        some (slide + AdapterCall.start, Guard.entered x c slide 30) ∧
       Guard.run (Guard.entered x c slide) m = some (y,34) ∧
       execute setupWords y m = some (delivered y m b) ∧
       target slide = some (slide + AdapterCall.batch, link slide)) ∧
      supply x m b data slide (blockStart i) (blockEnd i) = part y m b data (link slide) := by
  obtain ⟨calls, decoded, count, ok⟩ := Guard.closure x m layout.lengths slide
  obtain ⟨c, member, whereAt, lo, hi⟩ := selectAt decoded count i index
  obtain ⟨jump, _, _, _, _, passed, _⟩ := ok c member
  let y := Guard.ready (Guard.entered x c slide) 1000000
  have entry : Incoming y (x 31) (x 20) (blockStart i) (blockEnd i) :=
    ⟨rfl, lo, rfl, by change c.hi - c.lo = _; rw [hi, lo], rfl⟩
  refine ⟨c, whereAt, entry, ⟨jump, passed, (setup layout entry).2, branch slide⟩, ?_⟩
  rw [supply, whereAt]
  rfl

theorem preparedAt (layout : Layout m (x 31) (x 20) 1000000 b data)
    (slide : Word) (i : Nat) (index : i < 16) :
    Driver.Prepared (x 31) 1000000 b data (blockStart i) (blockEnd i)
      (supply x m b data slide (blockStart i) (blockEnd i)) := by
  obtain ⟨_, _, entry, _, actual⟩ := handoffAt layout slide i index
  obtain ⟨lo, hi, _⟩ := Driver.schedule i index
  rw [actual]
  apply prepared layout entry (by omega)
  change _ ≤ 1000000
  omega

theorem framed (layout : Layout m (x 31) (x 20) 1000000 b data)
    (slide : Word) (i : Nat) (index : i < 16) (q : Word) (above : (x 31).toNat ≤ q.toNat) :
    (supply x m b data slide (blockStart i) (blockEnd i)).mem q = m q := by
  obtain ⟨_, _, entry, _, actual⟩ := handoffAt layout slide i index
  rw [actual]
  exact outsideFrame (setup layout entry).1 q (.inr above)

#print axioms branch
#print axioms handoffAt
#print axioms preparedAt
#print axioms framed
end NiuePay.A64.Residual.Adapter
