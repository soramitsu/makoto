import SegmentReplay
import SegmentRetailData

/-! A concrete composition for the grouped million-row retail chain.

SegmentRetailData contains the complete candidate register, stack and result
images in little-endian order. Each independent execution still has to
establish its two snapshots and the exact number of successful steps.
A single immutable map models observed memory outside the two buffers.
If only a slice of an input column is instantiated, the local simulation
premise must also cover the omitted bytes. -/
namespace NiuePay.SegmentRetail
open SegmentReplay SegmentRetailData
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

abbrev Bytes := Addr → Option (BitVec 8)
def raw (i : Nat) := snapshots.getD i ⟨0, 0, 0, 0, 0, 0, 0⟩
def duration (i : Nat) := costs.getD i 0
def octet (n offset : Nat) : BitVec 8 := BitVec.ofNat 8 (n >>> (8*offset))

abbrev onStack (a : Addr) := 0x30ffff000 ≤ a.toNat ∧ a.toNat < 0x310000000
abbrev onResult (a : Addr) := 0x330000fa0 ≤ a.toNat ∧ a.toNat < 0x330001000

def memory (fixed : Bytes) (s : Snapshot) (a : Addr) : Option (BitVec 8) :=
  if onStack a then some (octet s.stack (a.toNat-0x30ffff000))
  else if onResult a then some (octet s.result (a.toNat-0x330000fa0))
  else fixed a

def point (fixed : Bytes) (i : Nat) : View :=
  let s := raw i
  { pc := BitVec.ofNat 64 s.pc, sp := BitVec.ofNat 64 s.sp, nzcv := BitVec.ofNat 4 s.flags
    x := fun k => BitVec.ofNat 64 (s.x >>> (64*k.val))
    q := fun k => BitVec.ofNat 128 (s.q >>> (128*k.val))
    mem := memory fixed s }

def location (i : Nat) : Addr :=
  if i = 0 then 0x100177628
  else if i = 33 then 0x340000000
  else if i % 2 = 1 then 0x1001b89d0
  else 0x100184aac

/-- At every batch return X0 records the exact range width and X1 the
success code. All other checkpoints include PC, SP and the platform register. -/
theorem layout :
    snapshots.length = 34 ∧ costs.length = 33 ∧
    (∀ i : Fin 34, (raw i).pc = (location i).toNat ∧
      (raw i).sp = (if i.val = 0 ∨ i.val = 33 then 0x30ffff5b0 else 0x30ffff440) ∧
      ((raw i).x >>> (64*18)) % 2^64 = 0x12345678) ∧
    (∀ i : Fin 16, (raw (2*i.val+2)).x % 2^128 =
      min 65535 (1000000 - i.val*65535)) ∧
    (∀ i : Fin 33, 0 < duration i ∧ (raw i).result = (raw 0).result) := by decide

def piece (fixed : Bytes) (i : Nat) : Segment :=
  ⟨point fixed i, point fixed (i+1), duration i, fun a => onStack a ∨ (i = 32 ∧ onResult a)⟩

def path (fixed : Bytes) := (List.range 33).map (piece fixed)
def offset (i : Nat) := ((List.range i).map duration).sum

private theorem cost (fixed : Bytes) (i : Nat) :
    total ((List.range i).map (piece fixed)) = offset i := by
  rw [total, List.map_map]
  rfl

theorem counts (fixed : Bytes) :
    (path fixed).length = 33 ∧ total (path fixed) = 20069979 := by
  unfold path
  rw [List.length_map, List.length_range, cost]
  exact ⟨rfl, by decide⟩

private theorem joinsFrom (fixed : Bytes) (n i : Nat) :
    Joins (point fixed i) ((List.range' i n).map (piece fixed)) (point fixed (i+n)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, show i+n.succ = i+1+n by omega]
    exact ⟨rfl, ih (i+1)⟩

theorem aligned (fixed : Bytes) :
    Joins (point fixed 0) (path fixed) (point fixed 33) := by
  rw [path, List.range_eq_range']
  exact joinsFrom fixed 33 0

/-- Only the final caller segment may change the result buffer. -/
theorem framed (fixed : Bytes) (p : Segment) (h : p ∈ path fixed) : Framed p := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have bound := List.mem_range.mp hi
  intro a outside
  have off : ¬onStack a := fun hit => outside (.inl hit)
  change memory fixed (raw (i+1)) a = memory fixed (raw i) a
  simp only [memory, if_neg off]
  by_cases result : onResult a
  · have earlier : i ≠ 32 := fun last => outside (.inr ⟨last, result⟩)
    have keep := layout.2.2.2.2
    have h₁ : (raw i).result = (raw 0).result := (keep ⟨i,bound⟩).2
    have h₂ : (raw (i+1)).result = (raw 0).result := (keep ⟨i+1,by omega⟩).2
    rw [h₁, h₂]
  · simp [result]

variable {S : Type} {m : Machine S} {fixed : Bytes} {s : S}

/-- The trusted bridge must supply these facts at each reference segment.
Local in Along quantifies over every admissible pre-state with the same
projection, including different hidden state left by preceding segments. -/
def Evidence (m : Machine S) (fixed : Bytes) : Prop :=
  ∀ i, i < 33 → ∃ u v, m.view u = point fixed i ∧ run m (duration i) u = some v ∧
    m.view v = point fixed (i+1) ∧ Along m (duration i) u

private theorem certified (ok : Evidence m fixed) (p : Segment) (h : p ∈ path fixed) :
    Verified m p := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have bound := List.mem_range.mp hi
  exact ⟨(layout.2.2.2.2 ⟨i,bound⟩).1, ok i bound⟩

private theorem splitAt (fixed : Bytes) (i : Nat) (hi : i < 33) :
    ∃ tail, path fixed = (List.range i).map (piece fixed) ++ piece fixed i :: tail := by
  let n := 32 - i
  have eq : 33 = i + 1 + n := by unfold n; omega
  unfold path
  rw [eq, List.range_add, List.range_succ, List.map_append, List.map_append]
  simp [List.append_assoc]

theorem position (valid : m.allowed s) (start : m.view s = point fixed 0)
    (ok : Evidence m fixed) (i : Nat) (hi : i < 33) :
    ∃ a b, run m (offset i) s = some a ∧ m.view a = point fixed i ∧
      run m (offset i + duration i) s = some b ∧ m.view b = point fixed (i+1) := by
  obtain ⟨tail, eq⟩ := splitAt fixed i hi
  have joined := aligned fixed
  have covered := certified ok
  rw [← start, eq] at joined
  rw [eq] at covered
  have reached := checkpoint valid joined covered
  rw [cost] at reached
  exact reached

/-- The Rust result tuple uses low then high limb for each 128-bit field. -/
def output : Nat :=
  [83800600, 0, 79651843, 0, 4148757, 0, 1599865, 0, 199782, 800218, 10690050, 0].foldr
    (fun word more => word + (more <<< 64)) 0

theorem published (fixed : Bytes) (a : Addr) (hit : onResult a) :
    (point fixed 33).mem a = some (octet output (a.toNat-0x330000fa0)) := by
  have off : ¬onStack a := by unfold onStack; unfold onResult at hit; omega
  have words : (raw 33).result = output := by decide
  change memory fixed (raw 33) a = _
  rw [memory, if_neg off, if_pos hit, words]

theorem retail (valid : m.allowed s) (start : m.view s = point fixed 0)
    (ok : Evidence m fixed) :
    (m.view s).pc = 0x100177628 ∧
    ∃ t, run m 20069979 s = some t ∧ m.allowed t ∧ m.view t = point fixed 33 ∧
      (m.view t).pc = 0x340000000 ∧ (m.view t).sp = 0x30ffff5b0 ∧
      (∀ a, onResult a → (m.view t).mem a = some (octet output (a.toNat-0x330000fa0))) ∧
      ∀ a, ¬onStack a → ¬onResult a → (m.view t).mem a = (m.view s).mem a := by
  have joined := aligned fixed
  rw [← start] at joined
  obtain ⟨t, ran, allowed, same, stable⟩ := replay valid joined (certified ok) (framed fixed)
  rw [(counts fixed).2] at ran
  refine ⟨by rw [start]; rfl, t, ran, allowed, same, ?_, ?_, ?_, ?_⟩
  · rw [same]; rfl
  · rw [same]; rfl
  · rw [same]; exact published fixed
  · intro a off out
    apply stable a
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact fun h => h.elim off (fun pair => out pair.2)

#print axioms layout
#print axioms counts
#print axioms aligned
#print axioms framed
#print axioms position
#print axioms published
#print axioms retail
end NiuePay.SegmentRetail
