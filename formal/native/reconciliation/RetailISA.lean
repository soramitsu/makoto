import RetailDecode
import OperationalNormal

/-! Relate the executable effects to architectural state. An instruction
can commit only after the ordered accesses have succeeded. Values used
for register and control updates come from the instruction semantics. -/
namespace NiuePay.RetailISA
open SegmentReplay (View)
open OperationalStep (MemoryEvent applyEvents)
open RetailDecode
set_option autoImplicit false

def registers (v : View) (i : Nat) : Nat :=
  if h : i < 31 then (v.x ⟨i,h⟩).toNat
  else if i = 31 then v.sp.toNat
  else if i = 32 then v.nzcv.toNat
  else if h : i-33 < 32 then (v.q ⟨i-33,h⟩).toNat else 0

def memory (v : View) : Memory :=
  fun a => (v.mem (BitVec.ofNat 64 a)).map BitVec.toNat

def events : Option Transfer → List MemoryEvent
  | none => []
  | some t => (List.range t.bytes).map fun i =>
    let j := addressOffset t i
    ⟨t.store, BitVec.ofNat 64 (t.address+j), BitVec.ofNat 8 (t.value >>> (8*j))⟩

def render (v : View) (e : Effect) (m : SegmentRetail.Bytes) : View :=
  let r := updated e.writes (registers v)
  { pc := BitVec.ofNat 64 e.next
    sp := BitVec.ofNat 64 (r 31)
    nzcv := BitVec.ofNat 4 (r 32)
    x := fun i => BitVec.ofNat 64 (r i.val)
    q := fun i => BitVec.ofNat 128 (r (33+i.val))
    mem := m }

def normal : OperationalStep.Normal := fun v w =>
  match execute (registers v) (memory v) v.pc.toNat w with
  | none => ([],none)
  | some e =>
    let log := events e.data
    (log,(applyEvents v.mem log).map (render v e))

theorem commit {v : View} {w : Nat} {t : View} (h : (normal v w).2 = some t) :
    ∃ e m, execute (registers v) (memory v) v.pc.toNat w = some e ∧
      (normal v w).1 = events e.data ∧ applyEvents v.mem (events e.data) = some m ∧
      render v e m = t := by
  unfold normal at h ⊢
  cases he : execute (registers v) (memory v) v.pc.toNat w with
  | none => simp [he] at h
  | some e =>
    simp only [he, Option.map_eq_some_iff] at h
    obtain ⟨m,ok,eq⟩ := h
    exact ⟨e,m,rfl,rfl,ok,eq⟩

theorem consistent : OperationalNormal.Consistent normal := by
  intro v w t h
  obtain ⟨e,m,_,log,ok,rfl⟩ := commit h
  rw [log,ok]
  rfl

theorem frame {v : View} {w : Nat} {t : View} (h : (normal v w).2 = some t)
    {a : SegmentReplay.Addr}
    (off : ∀ x ∈ (normal v w).1, x.writing = true → x.address ≠ a) :
    t.mem a = v.mem a :=
  OperationalStep.preserve (consistent _ _ _ h) off

end NiuePay.RetailISA

#print axioms NiuePay.RetailISA.commit
#print axioms NiuePay.RetailISA.consistent
#print axioms NiuePay.RetailISA.frame
