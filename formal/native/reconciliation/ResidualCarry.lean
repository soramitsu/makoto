import ResidualArguments

/-!
A caller may supply fresh descriptors and backing bytes for every call.
Only the 96 bytes at the fixed ledger address are carried to the next
invocation. The accumulated count is an unbounded natural number.
-/
namespace NiuePay.A64.Residual.Chain
open NiuePay.Batch Bytes Arguments
open DeltaStream (Report observe)
set_option autoImplicit false
set_option maxHeartbeats 5000000

structure Part where
  mem : Memory
  x : Registers
  sp : Word
  last : Word
  args : Inputs
  data : Data

def Part.rows (p : Part) := AdaptiveBatch.rows p.data 0 p.args.lengths.kind.toNat

structure Ready (base : Word) (p : Part) : Prop where
  ledger : p.x 0 = base
  shape : p.args.lengths.valid
  abi : Convention p.mem p.x p.sp p.last p.args
  backing : Backing p.mem p.args.bases p.args.lengths p.data
  columns : ∀ c, c < 8 →
    Stores.Separate base (p.args.bases c).toNat (p.args.lengths.kind.toNat * stride c)
  stack : Stores.Separate base (p.sp.toNat - 544) 552

def prepare (base : Word) (m fresh : Memory) : Memory :=
  fun p => if p.toNat < base.toNat ∨ base.toNat + 96 ≤ p.toNat then fresh p else m p

variable {base : Word} {m : Memory} {s : Totals} {p : Part}

theorem carry (before : Stores.RecordAt m base s) (fresh : Memory) :
    Stores.RecordAt (prepare base m fresh) base s ∧
    Stores.Framed base fresh (prepare base m fresh) := by
  refine ⟨⟨before.fit, before.aligned, ?_⟩, fun q h => if_pos h⟩
  intro j k hj hk
  unfold prepare
  rw [if_neg, before.bytes j k hj hk]
  have fit := before.fit
  have addr : (Stores.address base j k).toNat = base.toNat + 8*j + k := by
    unfold Stores.address Stores.slotAddress
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 8*j < 2^64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + 8*j < 2^64 by omega),
      Nat.mod_eq_of_lt (show k < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  rw [addr]
  omega

-- Each execution returns the actual register observations and final memory.
abbrev Invoke := Memory → Registers → Word → Option (Outcome Totals × Memory)

def Correct (invoke : Invoke) :=
  ∀ (base : Word) (m : Memory) (s : Totals) (p : Part),
    Stores.RecordAt m base s → Ready base p →
    ∃ out : Outcome Totals, ∃ after : Memory,
      invoke (prepare base m p.mem) p.x p.sp = some (out, after) ∧
      Stores.RecordAt after base out.totals ∧ Exact step s p.rows out

def drive (invoke : Invoke) (base : Word) (m : Memory) (k : Nat) :
    List Part → Option (Report × Memory)
  | [] => do
    let s ← Stores.readTotals m base
    return (⟨s, k, 0⟩, m)
  | part :: more => do
    let (out, after) ← invoke (prepare base m part.mem) part.x part.sp
    let next := k + out.accepted.toNat
    if out.code = 0 then drive invoke base after next more
    else return (⟨out.totals, next, out.code⟩, after)

theorem compose {invoke : Invoke} (checked : Correct invoke)
    (initial : Stores.RecordAt m base s) (k : Nat) (parts : List Part)
    (ready : ∀ part ∈ parts, Ready base part) :
    ∃ after, drive invoke base m k parts =
      some (observe s k (parts.map Part.rows).flatten, after) ∧
      Stores.RecordAt after base (observe s k (parts.map Part.rows).flatten).totals := by
  induction parts generalizing s m k with
  | nil =>
    refine ⟨m, ?_, initial⟩
    rw [drive, Stores.readback initial]
    rfl
  | cons part more ih =>
    obtain ⟨out, after, result, image, rows⟩ := checked base m s part initial (ready part (by simp))
    simp only [List.map_cons, List.flatten_cons, DeltaStream.extend rows, drive, result,
      Option.bind_eq_bind, Option.bind_some]
    by_cases ok : out.code = 0
    · simp only [ok, if_true]
      exact ih image (k + out.accepted.toNat) (fun q h => ready q (by simp [h]))
    · simp only [ok, if_false]
      exact ⟨after, rfl, image⟩

#print axioms carry
#print axioms compose
end NiuePay.A64.Residual.Chain
