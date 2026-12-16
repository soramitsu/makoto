import DeferredPath
import DeferredSlots
import DeferredHandoff
import DeferredKeep

/-!
One decoded block of the Rust timing closure. An ABI mismatch, a missing
memory byte or a failed interpretation is a fault (none). A rejected row
is a successful call followed by a branch to the assertion.
-/
namespace NiuePay.A64.Deferred.Send
open NiuePay.Batch ColumnMemory ClosureFrame
open ClosureMemory (Header)
open ClosureCalls (Call)
open Path (args link lengths)
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

abbrev Noise := Nat → Nat → Nat → Word

def send (image : List Nat) (first slide : Word) (x : Regs) (s : Setup) (c : Call)
    (m : Memory) (noise : Noise) : Option (Memory × Option Nat) := do
  let (pc, lr) ← ClosureCalls.jump image first slide c.site
  if pc ≠ slide + AdapterCall.start then none else
    let y := args s c lr
    let (r, z, post) ← Handoff.perform slide y m (noise c.site)
    if r.target = lr ∧ r.lr = lr ∧ r.sp = s.sp ∧ r.fp = s.fp ∧
        z 19 = s.x19 ∧ z 20 = s.x20 then
      let expected := Path.counter c z
      return (Slots.emit x post r.count r.code expected,
        Path.route c expected (ClosureCalls.observe r.count r.code))
    else none

structure State (x : Regs) (cols : Word) (b : Bases) (rows : List Row)
    (entry m : Memory) (t : Totals) : Prop where
  header : Header m cols b lengths
  source : Backing m b lengths rows
  record : RecordMemory.Represents m (sp x) t
  saves : Stable x entry m
  other : ∀ q, ¬(View480.space x).contains q → m q = entry q

variable {x : Regs} {cols : Word} {b : Bases} {rows : List Row}
  {entry m post : Memory} {t u : Totals} {image : List Nat}
  {first slide : Word} {s : Setup} {c : Call}

theorem advance (p : View480.Private x cols b lengths) (st : State x cols b rows entry m t)
    (new : RecordMemory.Represents post (sp x) u) (delta : Handoff.Changes x m post)
    (count status expected : Word) :
    State x cols b rows entry (Slots.emit x post count status expected) u := by
  have scratch := Slots.outside p.frame post count status expected
  obtain ⟨lo, mid, hi⟩ := View480.splitStack p
  have top := (spBounds p.frame).1
  have same : ∀ q, ¬(View480.space x).contains q → Slots.emit x post count status expected q = m q := by
    intro q away
    unfold Region.contains at away
    exact (scratch q (by omega)).trans (delta q (by omega))
  refine ⟨Keep.header p same st.header, Keep.backing p same st.source, ⟨new.toValid, ?_⟩, ?_,
    fun q h => (same q h).trans (st.other q h)⟩
  · intro i hi
    exact (scratch _ (.inl (by rw [new.toValid.address hi]; omega))).trans (new.bytes i hi)
  · intro q saved
    have pos : (sp x).toNat + 128 ≤ q.toNat := by
      have base : (offset (sp x) 128).toNat ≤ q.toNat := saved.1
      rwa [p.frame.position (by decide : 128 < 176)] at base
    exact (scratch q (.inr pos)).trans ((delta q (.inr (by omega))).trans (st.saves q saved))

private theorem sent {out : Outcome Totals} {last : Memory} {noise : Noise}
    (site : Path.Bound image first slide s c) (source : Backing m b lengths rows)
    (small : out.code < 256)
    (actual : let y := args s c (link first slide c)
      Handoff.perform slide y m (noise c.site) =
        some (Handoff.resume y out, Handoff.live y slide out, last)) :
    let xs := selection rows c.lo c.hi
    send image first slide x s c m noise =
      some (Slots.emit x last out.accepted (BitVec.ofNat 64 out.code) c.expected,
        if out.accepted.toNat = xs.length ∧ out.code % 256 = 0 then none else some 278) := by
  let y := args s c (link first slide c)
  let z := Handoff.live y slide out
  unfold send
  refine Option.bind_eq_some_iff.mpr ⟨_, site.jump, ?_⟩
  simp only [ne_eq, not_true_eq_false, if_false]
  refine Option.bind_eq_some_iff.mpr ⟨_, actual, ?_⟩
  have regs : y 30 = link first slide c ∧ y 30 = link first slide c ∧
      y 31 = s.sp ∧ y 29 = s.fp ∧ z 19 = s.x19 ∧ z 20 = s.x20 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have count : Path.counter c z = c.expected :=
    Path.counterEq (s := s) (lr := link first slide c) rfl
  change (if y 30 = link first slide c ∧ y 30 = link first slide c ∧
      y 31 = s.sp ∧ y 29 = s.fp ∧ z 19 = s.x19 ∧ z 20 = s.x20 then
    some (Slots.emit x last out.accepted (BitVec.ofNat 64 out.code) (Path.counter c z),
      Path.route c (Path.counter c z)
        (ClosureCalls.observe out.accepted (BitVec.ofNat 64 out.code)))
    else none) = _
  rw [if_pos regs, count, Path.tested site source out small]

theorem transfer (p : View480.Private x cols b lengths)
    (st : State x cols b rows entry m t) (stack : s.sp = sp x) (ref : s.x20 = cols)
    (site : Path.Bound image first slide s c) (noise : Noise) :
    let xs := selection rows c.lo c.hi
    ∃ out next, Linked.call (DeltaStream.shape xs.length) t xs = some out ∧
      send image first slide x s c m noise = some (next,
        if out.accepted.toNat = xs.length ∧ out.code % 256 = 0 then none else some 278) ∧
      State x cols b rows entry next out.totals ∧ out.code < 256 ∧
      Slots.readPair x next 96 = some (ClosureCalls.observe out.accepted (BitVec.ofNat 64 out.code)) ∧
      Slots.readPair x next 112 = some (c.expected, 0) := by
  let y := args s c (link first slide c)
  have valid : validRange lengths (y 2) (y 3) := site.valid
  obtain ⟨out, last, act, result, change, run, contract⟩ :=
    Handoff.one (y := y) p st.header st.source stack (site.record.trans stack)
      (site.ref.trans ref) st.record valid slide (noise c.site)
  have count : (selection rows c.lo c.hi).length = (c.hi-c.lo).toNat := sliceSize st.source site.valid
  have lens : DeltaStream.shape (selection rows c.lo c.hi).length = sliceLengths (c.hi-c.lo) := by
    rw [count, DeltaStream.shape, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have small : out.code < 256 := Nat.lt_of_le_of_lt contract.bounds.1 (by decide)
  let status := BitVec.ofNat 64 out.code
  let next := Slots.emit x last out.accepted status c.expected
  refine ⟨out, next, ?_, ?_, advance p st result change _ _ _, small,
    Slots.readback p.frame last out.accepted status c.expected⟩
  · rw [lens]
    exact run
  · exact sent site st.source small act

#print axioms advance
#print axioms transfer
end NiuePay.A64.Deferred.Send
