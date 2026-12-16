import LifetimeOrder
import LifetimeStack

/-!
The only external step is a normal return from the linked deallocator
stub. Permit arbitrary changes to volatile registers, the heap, and the
dead stack below its entry SP. In particular, the last deallocation
need not preserve any bytes of the destructor's own frame.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1600000
set_option format.width 200

structure CPU where
  x : Regs
  mem : Memory

structure Return where
  cpu : CPU
  pc : Word

abbrev Primitive := CPU → Return

def Same (sp : Word) (m post : Memory) :=
  ∀ q : Word, sp.toNat ≤ q.toNat → q.toNat < sp.toNat + 768 → post q = m q

def Bank (x y : Regs) :=
  ∀ i, (19 ≤ i ∧ i ≤ 29 ∨ i = 31) → y i = x i

structure Effect (sp : Word) (u : CPU) (z : Return) : Prop where
  ret : z.pc = u.x 30
  regs : Bank u.x z.cpu.x
  memory : ∀ q : Word, (u.x 31).toNat ≤ q.toNat → q.toNat < sp.toNat + 768 →
    z.cpu.mem q = u.mem q

/-- A storage owner must supply real non-null allocations and a
deallocator which returns normally for valid requests. The order and
uniqueness of these requests are conclusions of the execution proof. -/
structure External (f : Primitive) (sp : Word) (ps : List Word) : Prop where
  nonnull : ∀ p, p ∈ ps → p ≠ 0
  returns : ∀ u, u.x 0 ∈ ps → u.x 0 ≠ 0 → (u.x 31 = sp - 32 ∨ u.x 31 = sp) →
    Effect sp u (f u)

structure Input (x : Regs) (m : Memory) (v : Vectors) (b : Bases) : Prop where
  room : 32 ≤ (x 31).toNat
  space : Allocated v b
  header : (x 31).toNat ≤ (x 0).toNat ∧ (x 0).toNat + 192 ≤ (x 31).toNat + 768
  live : Pusher.LiveHeaders m (x 0) v b

/-- The register and byte invariants at the next capacity load. -/
structure Live (x : Regs) (m : Memory) (c : Nat) (u : CPU) : Prop where
  head : u.x 19 = x 0
  first : c = 0 → u.x 0 = x 0
  sp : u.x 31 = x 31 - 32
  bank : ∀ i, 21 ≤ i → i ≤ 28 → u.x i = x i
  kept : Same (x 31) m u.mem
  saves : ∀ k, k < 32 → u.mem (offset (x 31 - 32) k) = Stack.save x m (offset (x 31 - 32) k)

variable {x : Regs} {m : Memory} {v : Vectors} {b : Bases} {c : Nat} {u : CPU}

theorem Input.inside (h : Input x m v b) {q : Word}
    (hit : (Bridge.heads (x 0)).contains q) :
    (x 31).toNat ≤ q.toNat ∧ q.toNat < (x 31).toNat + 768 := by
  change (x 0).toNat ≤ q.toNat ∧ q.toNat < (x 0).toNat + 192 at hit
  exact ⟨Nat.le_trans h.header.1 hit.1,Nat.lt_of_lt_of_le hit.2 h.header.2⟩

def start (x : Regs) (m : Memory) : CPU := ⟨Stack.enter x,Stack.save x m⟩

theorem started (h : Input x m v b) : Live x m 0 (start x m) := by
  obtain ⟨ptr,_,sp,bank,first⟩ := Stack.entered x
  exact ⟨ptr,fun _ => first,sp,bank,fun q lo _ => Stack.outside h.room m q (.inl lo),
    fun _ _ => rfl⟩

theorem Live.headers (inv : Live x m c u) (h : Input x m v b) :
    Pusher.LiveHeaders u.mem (x 0) v b := by
  apply Bridge.kept h.live
  intro q hit
  exact inv.kept q (h.inside hit).1 (h.inside hit).2

def source (c : Nat) (y : Regs) := if c = 0 then y 0 else y 19

theorem reads (h : Input x m v b) (inv : Live x m c u) (hc : c < 8) :
    read64 u.mem (offset (source c u.x) (24*c)) = some (BitVec.ofNat 64 (v c).cap) ∧
    read64 u.mem (offset (u.x 19) (24*c+8)) = some (b c) := by
  have hdr := inv.headers h
  have base : source c u.x = x 0 := by
    unfold source
    split
    · exact inv.first (by assumption)
    · exact inv.head
  rw [base,inv.head]
  constructor
  · apply littleEndian
    intro i hi
    rw [show offset (offset (x 0) (24*c)) i = offset (x 0) (24*c+i) by
      simp [offset,BitVec.add_assoc,BitVec.ofNat_add]]
    exact hdr.capacities c hc i hi
  · apply littleEndian
    intro i hi
    rw [show offset (offset (x 0) (24*c+8)) i = offset (x 0) (24*c+8+i) by
      simp [offset,BitVec.add_assoc,BitVec.ofNat_add]]
    exact hdr.data c hc i hi

theorem next (h : Input x m v b) (inv : Live x m c u) (t : CPU) (z : Return)
    (arg : Bank u.x t.x) (mem : t.mem = u.mem) (ok : Effect (x 31) t z) :
    Live x m (c+1) z.cpu := by
  have sp := (arg 31 (.inr rfl)).trans inv.sp
  have pos : (t.x 31).toNat = (x 31).toNat - 32 := by
    rw [sp]
    exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr h.room)
  refine ⟨(ok.regs 19 (by decide)).trans ((arg 19 (by decide)).trans inv.head),
    by omega,(ok.regs 31 (.inr rfl)).trans sp,?_,?_,?_⟩
  · intro i lo hi
    rw [ok.regs i (by omega),arg i (by omega),inv.bank i lo hi]
  · intro q lo hi
    rw [ok.memory q (by omega) hi,mem,inv.kept q lo hi]
  · intro k hk
    have atSave := Stack.position h.room hk
    rw [ok.memory _ (by omega) (by omega),mem,inv.saves k hk]

#print axioms Input.inside
#print axioms started
#print axioms Live.headers
#print axioms reads
#print axioms next
end NiuePay.A64.Deferred.Capture.Projection.Lifetime
