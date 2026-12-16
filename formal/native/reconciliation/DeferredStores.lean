import DeferredBytes
import DeferredFrame

/-!
Local refinement of stores through x0. At a store, x0 must still
refer to the opening record. The bank-to-memory relation constrains
every scalar field and leaves unknown cut fields unconstrained.
A successful finish must recover twelve scalars. This argument does
not supply the surrounding machine's memory or execution trace.
-/
namespace NiuePay.A64.Deferred.Stores
open NiuePay.Batch Bytes
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Offset and byte count of a record store. -/
def span : Op → Option (Nat × Nat)
  | .str _ 0 k => some (k,8)
  | .stp _ _ 0 k => some (k,16)
  | _ => none

private def checked (op : Op) : Bool :=
  match span op with
  | none => true
  | some (k,size) => k % 8 == 0 && k + size ≤ 96

/-- In instruction order, including the four shared suffix stores. -/
theorem sites : llvm.filterMap span =
    [(0,16),(16,16), (0,16),(16,16),(32,8), (0,16),(16,16),(32,8),
     (0,16),(16,16),(32,8), (40,16),(56,16),(72,16),(88,8)] := by rfl

variable {pc k size : Nat} {op : Op} {x : Call} {m mem : Memory} {n : Lengths}
  {cpu next : CPU} {row : Option Row} {v : Slice}

theorem bounded (site : code pc = some op) (hit : span op = some (k,size)) :
    k % 8 = 0 ∧ k + size ≤ 96 := by
  rw [codeEq] at site
  have all : llvm.all checked = true := by rfl
  have ok := List.all_eq_true.mp all op (List.mem_of_getElem? site)
  simpa [checked, hit] using ok

def Region (x : Call) :=
  (x.x 0).toNat + 96 ≤ 2^64 ∧ (x.x 0).toNat % 8 = 0

def Slot (k : Nat) := k % 8 = 0 ∧ k + 8 ≤ 96

theorem location (region : Region x) (slot : Slot k) :
    (offset (x.x 0) k).toNat = (x.x 0).toNat + k ∧
    (offset (x.x 0) k).toNat % 8 = 0 ∧
    (offset (x.x 0) k).toNat + 8 ≤ (x.x 0).toNat + 96 := by
  unfold Region at region
  unfold Slot at slot
  rw [offsetExact (by omega)]
  omega

def write (mem : Memory) (p : Word) (w : Word) : Memory :=
  fun q => if q.toNat < p.toNat ∨ p.toNat + 8 ≤ q.toNat then mem q
           else some (lane w (q.toNat - p.toNat))

def Outside (mem now : Memory) (x : Call) (k size : Nat) :=
  ∀ q, q.toNat < (x.x 0).toNat + k ∨ (x.x 0).toNat + k + size ≤ q.toNat →
    now q = mem q

theorem writeEq (region : Region x) (slot : Slot k) (w : Word) (mem : Memory) :
    let now := write mem (offset (x.x 0) k) w
    Stored now ((x.x 0).toNat + k) w ∧ Outside mem now x k 8 := by
  have loc := (location region slot).1
  have fits := region.1
  have bound := slot.2
  constructor
  · intro i lt
    have pos : (x.x 0).toNat + k + i < 2^64 := by omega
    simp only [write, loc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt pos]
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
  · intro q h
    rw [write, loc, if_pos h]

def Represents (mem : Memory) (x : Call) (n : Lengths) (cpu : CPU) :=
  ∀ o, Slot o → ∀ w, scalar n (cpu.dst o) = some w →
    Stored mem ((x.x 0).toNat + o) w

private def source (cpu : CPU) (r : Nat) : Value :=
  if r == 31 then .small 0 else cpu.x r

private def bank (cpu : CPU) (k : Nat) (val : Value) : CPU :=
  {cpu with dst := fun i => if i == k then val else cpu.dst i, dirty := true}

/-- A symbolic non-scalar may denote any word. The concrete choice
disappears whenever the typed CPU supplies a scalar. -/
private def store (mem : Memory) (x : Call) (n : Lengths) (k : Nat)
    (val : Value) (unknown : Word) : Memory :=
  write mem (offset (x.x 0) k) ((scalar n val).getD unknown)

private theorem storeOne (region : Region x) (slot : Slot k)
    (rep : Represents mem x n cpu) (val : Value) (unknown : Word) :
    let now := store mem x n k val unknown
    Represents now x n (bank cpu k val) ∧ Outside mem now x k 8 := by
  obtain ⟨written, elsewhere⟩ := writeEq region slot ((scalar n val).getD unknown) mem
  refine ⟨?_, elsewhere⟩
  intro i good w hw
  by_cases same : i = k
  · subst i
    simp [bank] at hw
    simpa only [store, hw, Option.getD_some] using written
  · simp [bank, same] at hw
    intro j hj
    have fits := region.1
    unfold Slot at good slot
    have bound : (x.x 0).toNat + i + j < 2^64 := by omega
    change write _ _ _ _ = _
    rw [elsewhere _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]; omega)]
    exact rep i good w hw j hj

private def put (cpu : CPU) (k : Nat) (val : Value) : Option CPU := do
  guard (k % 8 == 0)
  let .totals := cpu.x 0 | none
  guard (k < 96)
  return bank cpu k val

private theorem putEq (ptr : cpu.x 0 = .totals) (slot : Slot k) (val : Value) :
    put cpu k val = some (bank cpu k val) := by
  have lt : k < 96 := by have := slot.2; omega
  simp [put, ptr, slot.1, lt, guard]

private theorem single (ptr : cpu.x 0 = .totals) (slot : Slot k) (a : Nat) :
    transfer n row cpu (.str a 0 k) = some (bank cpu k (source cpu a)) := by
  change put cpu k (source cpu a) = _
  exact putEq ptr slot _

private theorem pair (ptr : cpu.x 0 = .totals) (left : Slot k) (right : Slot (k+8))
    (a b : Nat) :
    transfer n row cpu (.stp a b 0 k) =
      some (bank (bank cpu k (source cpu a)) (k+8) (source cpu b)) := by
  change (put cpu k (source cpu a)).bind (fun t => put t (k+8) (source cpu b)) = _
  rw [putEq ptr left, Option.bind_some]
  exact putEq (cpu := bank cpu k (source cpu a)) ptr right _

def emit (mem : Memory) (x : Call) (n : Lengths) (cpu : CPU) (unknown : Nat → Word) :
    Op → Memory
  | .str a 0 k => store mem x n k (source cpu a) (unknown a)
  | .stp a b 0 k =>
    let middle := store mem x n k (source cpu a) (unknown a)
    store middle x n (k+8) (source cpu b) (unknown b)
  | _ => mem

private theorem casesOf (hit : span op = some (k,size)) :
    (∃ a, op = .str a 0 k ∧ size = 8) ∨ (∃ a b, op = .stp a b 0 k ∧ size = 16) := by
  cases op <;> try contradiction
  · rename_i a b base off
    cases base <;> try contradiction
    cases Option.some.inj hit
    exact .inr ⟨_, _, rfl, rfl⟩
  · rename_i a base off
    cases base <;> try contradiction
    cases Option.some.inj hit
    exact .inl ⟨_, rfl, rfl⟩

/-- Every x0 store in the checked symbol admits this byte update. A
paired store reads both source registers from the incoming state. -/
theorem storeStep (region : Region x) (ptr : cpu.x 0 = .totals)
    (rep : Represents mem x n cpu) (site : code pc = some op)
    (hit : span op = some (k,size)) (step : transfer n row cpu op = some next)
    (unknown : Nat → Word) :
    let now := emit mem x n cpu unknown op
    Represents now x n next ∧ Outside mem now x k size := by
  obtain ⟨align, bound⟩ := bounded site hit
  rcases casesOf hit with ⟨a,rfl,rfl⟩ | ⟨a,b,rfl,rfl⟩
  · have slot : Slot k := ⟨align, bound⟩
    rw [single ptr slot] at step
    cases Option.some.inj step
    exact storeOne region slot rep (source cpu a) (unknown a)
  · have left : Slot k := ⟨align, by omega⟩
    have right : Slot (k+8) := by unfold Slot; omega
    rw [pair ptr left right] at step
    cases Option.some.inj step
    obtain ⟨mid, h₁⟩ := storeOne region left rep (source cpu a) (unknown a)
    obtain ⟨last, h₂⟩ := storeOne region right mid (source cpu b) (unknown b)
    refine ⟨last, ?_⟩
    intro p hp
    exact (h₂ p (by omega)).trans (h₁ p (by omega))

theorem preserve (site : code pc = some op) (hit : span op = some (k,size))
    (old : Writes m mem x) {now : Memory} (outside : Outside mem now x k size) :
    Writes m now x := by
  have bound := (bounded site hit).2
  intro p diff
  by_cases changed : now p = mem p
  · rw [changed] at diff
    exact old p diff
  · have range := mt (outside p) changed
    left
    omega

theorem initial {s : Totals} (opening : Bytes.Opening mem x s) (n : Lengths) :
    Represents mem x n (abi s) := by
  intro o valid w hw
  change scalar n (field s o) = some w at hw
  have index : o = 0 ∨ o = 8 ∨ o = 16 ∨ o = 24 ∨ o = 32 ∨ o = 40 ∨ o = 48 ∨
      o = 56 ∨ o = 64 ∨ o = 72 ∨ o = 80 ∨ o = 88 := by unfold Slot at valid; omega
  apply opening
  rcases index with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [field, scalar] at hw ⊢ <;> exact hw

theorem atLoop (mem : Memory) (x : Call) (n : Lengths) (fast : Bool)
    (o : Deferred.Opening) (d : Totals) (i neg : Word) :
    Represents mem x n (atHead fast o d i neg) := by
  intro k _ w hw
  contradiction

private theorem readField (region : Region x) (rep : Represents mem x n cpu)
    (k : Nat) (slot : Slot k) (w : Word) (hw : scalar n (cpu.dst k) = some w) :
    read64 mem (offset (x.x 0) k) = some w := by
  have cap := region.1
  have bound := slot.2
  exact (rep k slot w hw).read (location region slot).1 (by omega)

/-- All 96 bytes of a successful return are visible through the caller's
original x0 address, including the final low limb at offset 88. -/
theorem result (region : Region x) (rep : Represents mem x n cpu) {out : Outcome Totals}
    (done : finish n cpu = some (.done out)) :
    readOpening mem x = some out.totals := by
  unfold finish at done
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at done
  obtain ⟨_, _, w0,h0,w8,h8,w16,h16,w24,h24,w32,h32,w40,h40,w48,h48,
      w56,h56,w64,h64,w72,h72,w80,h80,w88,h88, _, _, _, _, stop⟩ := done
  cases stop
  have read := readField region rep
  simp only [readOpening,
    read 0 (by unfold Slot; decide) w0 h0, read 8 (by unfold Slot; decide) w8 h8,
    read 16 (by unfold Slot; decide) w16 h16, read 24 (by unfold Slot; decide) w24 h24,
    read 32 (by unfold Slot; decide) w32 h32, read 40 (by unfold Slot; decide) w40 h40,
    read 48 (by unfold Slot; decide) w48 h48, read 56 (by unfold Slot; decide) w56 h56,
    read 64 (by unfold Slot; decide) w64 h64, read 72 (by unfold Slot; decide) w72 h72,
    read 80 (by unfold Slot; decide) w80 h80, read 88 (by unfold Slot; decide) w88 h88]
  rfl

#print axioms sites
#print axioms bounded
#print axioms location
#print axioms writeEq
#print axioms storeStep
#print axioms preserve
#print axioms initial
#print axioms atLoop
#print axioms result
end NiuePay.A64.Deferred.Stores
