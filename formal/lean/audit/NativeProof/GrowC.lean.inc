import AppendCore

/-!
The process C growth path. A successful allocator result names a fresh
block. Null and a non-null sentinel are distinct on zero capacity.
An allocation request, a byte copy and a release are separate events.
-/
namespace NativeProof.GrowC
open ByteReserve (Word)
open WideReserve (Plan)
open HistoryTable (Space)

structure Program where
  limit : Word
  scaleLimit : Bool
  roomInclusive : Bool
  half : Word
  factor : Word
  oldScaled : Bool
  newScaled : Bool
  canonicalNull : Bool
  useNewSize : Bool
  minimum : Bool
  releaseOld : Bool
  keepOnError : Bool
  commit : Bool
  signal : Bool

def program : Program := @program@

def plan (p : Program) (len cap n stride : Word) : Plan :=
  let lim := if p.scaleLimit then p.limit / stride else p.limit
  if (if p.roomInclusive then n ≤ cap - len else n < cap - len) then .fits
  else if len > lim ∨ n > lim - len then .refuse
  else
    let want := len + n
    let next := if cap ≤ lim / p.half ∧ cap * p.factor > want then cap * p.factor else want
    .request next.toNat

theorem plan_eq (len cap n stride : Word) :
    plan program len cap n stride = WideReserve.nativePlan len cap n stride := by
  simp only [plan, program, if_true, WideReserve.nativePlan]

inductive Event where
  | alloc (bytes : Nat) (result : Option Nat)
  | copy (src dst bytes : Nat)
  | release (ptr : Nat)
  deriving DecidableEq

structure Receipt where
  ok : Bool
  cap : Nat
  ptr : Option Nat
  events : List Event
  deriving DecidableEq

def Receipt.space (r : Receipt) : Space :=
  ⟨r.ok, r.cap, r.events.filterMap (fun e => match e with
    | .alloc bytes _ => some bytes
    | _ => none)⟩

def reallocate (p : Program) (ptr fresh : Option Nat) (old newSize : Nat) : List Event :=
  let size := if p.useNewSize then newSize else old
  .alloc (if size = 0 then 1 else size) fresh ::
    match fresh, ptr with
    | some q, some src =>
      let count := if p.minimum then min old newSize else newSize
      [.copy src q count, .release (if p.releaseOld then src else q)]
    | _, _ => []

def run (p : Program) (len cap n stride : Word) (ptr fresh : Option Nat) : Receipt :=
  match plan p len cap n stride with
  | .fits => ⟨true, cap.toNat, ptr, []⟩
  | .refuse => ⟨false, cap.toNat, ptr, []⟩
  | .request next =>
    let target := BitVec.ofNat 64 next
    let src := if p.canonicalNull && cap.toNat == 0 then none else ptr
    let old := if p.oldScaled then cap * stride else cap
    let newSize := if p.newScaled then target * stride else target
    let events := reallocate p src fresh old.toNat newSize.toNat
    match fresh with
    | none => ⟨false, cap.toNat, if p.keepOnError then ptr else none, events⟩
    | some q => ⟨p.signal, if p.commit then next else cap.toNat, some q, events⟩

def transfer (old : Option Nat) (q count : Nat) : List Event :=
  match old with
  | none => []
  | some src => [.copy src q count, .release src]

def purchase (cap next stride : Nat) (ptr fresh : Option Nat) : Receipt :=
  let size := next * stride
  match fresh with
  | none => ⟨false, cap, ptr, [.alloc size none]⟩
  | some q => ⟨true, next, some q,
      .alloc size (some q) :: transfer (if cap = 0 then none else ptr) q (cap * stride)⟩

-- In particular both byte counts are exact even for the last permitted slot.
theorem receipt (len cap n stride : Word) (ptr fresh : Option Nat)
    (valid : len ≤ cap) (positive : stride ≠ 0) :
    run program len cap n stride ptr fresh =
      match WideReserve.nativePlan len cap n stride with
      | .fits => ⟨true, cap.toNat, ptr, []⟩
      | .refuse => ⟨false, cap.toNat, ptr, []⟩
      | .request next => purchase cap.toNat next stride.toNat ptr fresh := by
  unfold run
  rw [plan_eq]
  cases h : WideReserve.nativePlan len cap n stride with
  | fits | refuse => rfl
  | request next =>
    obtain ⟨old, size, larger, _⟩ := WideReserve.requestBytes valid positive h
    have pos : 0 < next * stride.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) larger
    have mn := Nat.min_eq_left (Nat.le_of_lt larger)
    cases fresh <;> cases ptr <;> by_cases empty : cap.toNat = 0 <;>
      simp [program, reallocate, purchase, transfer, old, size, mn, Nat.ne_of_gt pos, empty]

def requested (len cap n : Nat) (ptr fresh : Option Nat) :=
  run program (BitVec.ofNat 64 len) (BitVec.ofNat 64 cap) (BitVec.ofNat 64 n) 48 ptr fresh

-- The table observer hides addresses. The following result quantifies
-- over them before selecting representatives for the store interpreter.
theorem projection (len cap n : Nat) (ptr fresh : Option Nat)
    (room : len ≤ cap) (budget : cap ≤ WideReserve.slots 48) :
    (requested len cap n ptr fresh).space = AppendCore.allocate len cap n fresh.isNone := by
  have fit : cap < 2^64 := Nat.lt_of_le_of_lt budget (by decide)
  have le : BitVec.ofNat 64 len ≤ BitVec.ofNat 64 cap := by
    simpa only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt room fit)] using room
  rw [requested, receipt _ _ _ _ _ _ le (by decide), AppendCore.allocate]
  cases WideReserve.nativePlan (BitVec.ofNat 64 len) (BitVec.ofNat 64 cap)
      (BitVec.ofNat 64 n) 48 with
  | fits | refuse => simp [Receipt.space, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  | request next =>
    cases fresh <;> cases ptr <;> by_cases empty : cap = 0 <;>
      simp [purchase, transfer, Receipt.space, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, empty]

def grow (len cap n : Nat) (deny : Bool) : Space :=
  (requested len cap n (some 0) (if deny then none else some 1)).space

theorem agrees (len cap n : Nat) (deny : Bool) (room : len ≤ cap)
    (budget : cap ≤ WideReserve.slots 48) (_small : n < 2^64) :
    grow len cap n deny = AppendCore.allocate len cap n deny := by
  rw [grow, projection _ _ _ _ _ room budget]
  cases deny <;> rfl

@edits@

private def attempt (p : Program) := run p 2 2 1 48 (some 7) (some 9)

theorem alteredPlan :
    plan program 4 4 1 48 = .request 8 ∧ plan noDouble 4 4 1 48 = .request 5 ∧
    plan program 3 4 1 48 = .fits ∧ plan exactFit 3 4 1 48 = .request 8 ∧
    plan program 0 0 96076792050570582 48 = .refuse ∧
    plan unscaled 0 0 96076792050570582 48 = .request 96076792050570582 ∧
    plan program 48038396025285291 48038396025285291 1 48 = .request 48038396025285292 ∧
    plan overDouble 48038396025285291 48038396025285291 1 48 = .request 96076792050570582 :=
  by decide +kernel

theorem alteredTransfer :
    attempt program = ⟨true, 4, some 9, [.alloc 192 (some 9), .copy 7 9 96, .release 7]⟩ ∧
    (attempt shortCopy).events = [.alloc 192 (some 9), .copy 7 9 2, .release 7] ∧
    (attempt shortGrant).events = [.alloc 4 (some 9), .copy 7 9 4, .release 7] ∧
    (attempt oldGrant).events = [.alloc 96 (some 9), .copy 7 9 96, .release 7] ∧
    (attempt longCopy).events = [.alloc 192 (some 9), .copy 7 9 192, .release 7] ∧
    (attempt freeNew).events = [.alloc 192 (some 9), .copy 7 9 96, .release 9] ∧
    (run keepSentinel 0 0 1 48 (some 7) (some 9)).events =
      [.alloc 48 (some 9), .copy 7 9 0, .release 7] := by decide +kernel

theorem alteredReturn :
    (attempt stale).cap = 2 ∧ (attempt silent).ok = false ∧
    run program 2 2 1 48 (some 7) none = ⟨false, 2, some 7, [.alloc 192 none]⟩ ∧
    run lost 2 2 1 48 (some 7) none = ⟨false, 2, none, [.alloc 192 none]⟩ := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``plan_eq
  checkNativeProofAxioms ``receipt
  checkNativeProofAxioms ``projection
  checkNativeProofAxioms ``agrees
  checkNativeProofAxioms ``alteredPlan
  checkNativeProofAxioms ``alteredTransfer
  checkNativeProofAxioms ``alteredReturn

end NativeProof.GrowC
