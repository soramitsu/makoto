import HeapEpoch

/-! Checked access ranges through a monitored register root.
Distinguish an address computation from validation of an allocation ID.
A complete reference to a vector slot or limb must be byte-resident
before its pointer arithmetic can be represented on the host. -/
namespace NiuePay.HeapAccess
open HeapSafety HeapLayout HeapEpoch
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {t : Table} {x : Region} {index width length : Nat}

theorem indexed (ok : accept t = true) (live : x ∈ regions t)
    (nonzero : 0 < width) (extent : length * width ≤ x.bytes) (bound : index < length) :
    let a := x.start+index*width
    redeem (regions t) x.owner x.id a width = some a ∧
    ∀ i, i < width → a+i < 2^64 ∧
      (BitVec.ofNat 64 x.start + BitVec.ofNat 64 index * BitVec.ofNat 64 width +
       BitVec.ofNat 64 i).toNat = a+i := by
  have hi := Nat.mul_le_mul_right width bound
  rw [Nat.succ_mul] at hi
  have good := (valid ok).fits x live
  have within : Inside x (x.start+index*width) width := by
    unfold Inside
    omega
  refine ⟨redeemed.mpr ⟨rfl,x,live,rfl,rfl,within⟩,?_⟩
  intro i lo
  have fits := (byte good within lo).2.2
  unfold Good at good
  have indexSize := Nat.mul_le_mul_left index nonzero
  rw [Nat.mul_one] at indexSize
  refine ⟨fits,?_⟩
  simp only [BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show x.start < 2^64 by omega),
      Nat.mod_eq_of_lt (show index < 2^64 by omega),
      Nat.mod_eq_of_lt (show width < 2^64 by omega),
      Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show index*width < 2^64 by omega),
      Nat.mod_eq_of_lt (show x.start+index*width < 2^64 by omega),
      Nat.mod_eq_of_lt fits]

theorem limbs (ok : accept t = true) (live : x ∈ regions t) (kind : x.kind = 3)
    (used : Nat) (size : used ≤ x.bytes/8) (bound : index < used) :
    redeem (regions t) x.owner x.id (x.start+index*8) 8 = some (x.start+index*8) := by
  obtain ⟨i,hi,rfl⟩ := membership.mp live
  have shape := (entry ok hi).2.2
  have divided : (row t i).bytes % 8 = 0 := by
    split at shape
    · exact (by unfold Root at shape; omega)
    · exact shape.2.2.2.2.2.2.2.1 kind
  have cover : (row t i).bytes / 8 * 8 = (row t i).bytes := by omega
  exact (indexed ok live (by decide : 0 < 8) (Nat.le_trans (Nat.mul_le_mul_right 8 size) (Nat.le_of_eq cover))
    bound).1

/-- A write action records the register root and the captured ID. The
same owner may update several distinct allocations. -/
structure Store where
  owner : Nat
  id : Nat
  addr : Nat
  bytes : Nat
  data : Memory

def run (rs : List Region) (before : Memory) : List Store → Option Memory
  | [] => some before
  | s::ss => do
    let a ← redeem rs s.owner s.id s.addr s.bytes
    run rs (write before a s.bytes s.data) ss

theorem outside {rs : List Region} {before after : Memory} {log : List Store}
    {owner addr n a i : Nat} (ok : Valid rs) (done : run rs before log = some after)
    (other : ∀ s ∈ log, s.owner ≠ owner) (ref : resolve rs owner addr n = some a)
    (hi : i < n) : after (a+i) = before (a+i) := by
  induction log generalizing before with
  | nil =>
    rw [run] at done
    rw [Option.some.inj done]
  | cons s ss ih =>
    rw [run] at done
    cases resolved : redeem rs s.owner s.id s.addr s.bytes with
    | none => simp [resolved] at done
    | some p =>
      simp only [resolved,Option.bind_some,bind] at done
      exact (ih done (fun w hw => other w (List.mem_cons_of_mem _ hw))).trans
        (frame ok (live resolved) ref (other s List.mem_cons_self) hi before s.data)

variable {s : Stamp} {rest : List Stamp} {n i j k : Nat}
theorem atTick (ok : timeline n s rest = true) (hi : i < n) :
    accept (current s rest i) = true ∧ Valid (regions (current s rest i)) :=
  ⟨(epochs (Bool.and_eq_true_iff.mp ok).2
       (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 i).1,
   available ok hi⟩

theorem reuse (ok : timeline n s rest = true) (ij : i ≤ j) (jk : j ≤ k) (hk : k < n)
    {x y : Region} (hx : x ∈ regions (current s rest i)) (hy : y ∈ regions (current s rest j))
    (addr : x.base = y.base) (newId : x.id ≠ y.id) (p w : Nat) :
    redeem (regions (current s rest k)) x.owner x.id p w = none := by
  have hi : i < n := by omega
  have hj : j < n := by omega
  have gone := replacement (atTick ok hi).1 (atTick ok hj).1 (across ok ij hj) hx hy addr newId
  exact stale (atTick ok hi).1 hx (across ok ij hj) gone (across ok jk hk) p w

/-- Expand the sparse certificate using these two constructors. They let
each potentially large finite layout check have a distinct kernel proof. -/
theorem extend {next : Stamp} (later : decide (s.tick < next.tick) = true)
    (step : transition s.table next.table = true) (safe : accept next.table = true)
    (tail : chain n next rest = true) : chain n s (next::rest) = true := by
  simp only [chain,later,step,safe,tail,Bool.and_self]

theorem start (atZero : decide (s.tick = 0 ∧ n ≤ 2^64) = true)
    (safe : accept s.table = true) (tail : chain n s rest = true) :
    timeline n s rest = true := by
  simp only [timeline,atZero,safe,tail,Bool.and_self]

#print axioms indexed
#print axioms limbs
#print axioms outside
#print axioms atTick
#print axioms reuse
#print axioms extend
#print axioms start
end NiuePay.HeapAccess
