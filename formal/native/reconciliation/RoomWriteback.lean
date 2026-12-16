import RoomEntry
import RecordMemory

/-!
The shared writeback sequence of the 290-word ARM64 batch. The machine
keeps its tagged stack frame. Caller stores also update byte-addressed
memory at the supplied base. The theorem starts at instruction 272,
after any path-specific moves into the shared output registers.
-/
namespace NiuePay.A64.Room.Writeback
open NiuePay.Batch ColumnMemory RecordMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- A failed decode must not hide a possible store. SP-relative transfers
-- access the private frame and are excluded from this caller inventory.
def callerSites : Nat → List Nat → Option (List Nat)
  | _, [] => some []
  | pc, w :: ws => do
    let op ← decodeRoom pc w
    let rest ← callerSites (pc + 1) ws
    match op with
    | .base (.memory false _ a _) | .base (.pair false _ _ a _) =>
      return if a == 31 then rest else pc :: rest
    | _ => return rest

theorem onlyCallerStores :
    callerSites 0 image = some [272, 273, 274, 275, 276, 278] := by rfl

def block (words : List Nat) : Option (List Instr) :=
  (List.range 7).mapM fun i => do
    let pc := 272 + i
    let .base op ← decodeRoom pc (← words[pc]?) | none
    return op

theorem linkedBlock : block image = some [
    .pair false 9 13 0 0, .pair false 14 15 0 16, .pair false 16 2 0 32,
    .pair false 3 10 0 48, .pair false 11 12 0 64, .memory true 9 31 8,
    .pair false 4 9 0 80] := by rfl

-- Read both payloads from the incoming machine state. The only other
-- supported instruction is a stack load. Its effect is in transfer.
def effect (c : Context) (s : CPU) (p : Word) (m : Memory) : Instr → Option Memory
  | .memory true _ 31 _ => some m
  | .pair false a b 0 k => do
    let x ← scalar c (s.x a)
    let y ← scalar c (s.x b)
    return write64 (write64 m (offset p k) x) (offset p (k+8)) y
  | _ => none

def replay (c : Context) (p : Word) : List Instr → CPU → Memory → Option (CPU × Memory)
  | [], s, m => some (s, m)
  | op :: ops, s, m => do
    let u ← transfer c s op
    let n ← effect c s p m op
    replay c p ops u n

def execute (words : List Nat) (c : Context) (s : CPU) (p : Word) (m : Memory) :=
  (block words).bind fun ops => replay c p ops s m

variable {c : Context} {p : Word} {m n : Memory} {s u : CPU} {t : Totals}

/-- Incoming live registers, spill and frame at PC 272. All registers
and stack slots not used for writeback are left arbitrary. -/
def live (s : CPU) (t : Totals) : CPU where
  frame := true
  flags := s.flags
  x := fun r => match r with
    | 0 => .totals
    | 9 => .word t.m
    | 13 => .word t.sh
    | 14 => .word t.sl
    | 15 => .word t.ch
    | 16 => .word t.cl
    | 2 => .word t.wh
    | 3 => .word t.wl
    | 10 => .word t.p
    | 11 => .word t.qh
    | 12 => .word t.ql
    | 4 => .word t.ph
    | _ => s.x r
  stack := write s.stack 8 (.word t.pl)

/-- Reduction through the actual seven instructions, including re-use
of x9 for the final low word after the first pair has consumed it. -/
theorem liveTransfers (c : Context) (s : CPU) (t : Totals) (p : Word) (m : Memory) :
    ∃ u, execute image c (live s t) p m = some (u, writeFields m p t slots) ∧
      u.x 9 = .word t.pl ∧ u.stored = true ∧ totalsAt c u.stores = some t := by
  unfold execute
  rw [linkedBlock]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

def Outside (p : Word) (m n : Memory) : Prop :=
  ∀ q, ¬(totalsArea p).contains q → n q = m q

private theorem outsideWord (valid : Valid p) {k : Nat} (slot : k ∈ slots) (x : Word) :
    Outside p m (write64 m (offset p k) x) := by
  intro q h
  change ¬(p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + 96) at h
  have low := valid.address ((slot_iff k).mp slot).1
  have high := (valid.word slot).2.1
  rw [write64, if_neg (by omega)]

private theorem preserveStep (snap : Snapshot c s m p) {op : Instr}
    (accepted : transfer c s op = some u) (bytes : effect c s p m op = some n) :
    Snapshot c u n p ∧ Outside p m n := by
  unfold effect at bytes
  split at bytes
  · cases bytes
    simp only [transfer, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
    obtain ⟨_, _, rfl⟩ := accepted
    exact ⟨snap.preserve rfl rfl (fun _ _ => rfl), fun _ _ => rfl⟩
  · simp only [bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at bytes
    obtain ⟨x, hx, y, hy, rfl⟩ := bytes
    refine ⟨acceptedPair snap (by decide : 0 ≠ 31) accepted hx hy, ?_⟩
    simp only [transfer, bind, Option.bind_eq_some_iff] at accepted
    obtain ⟨_, first, second⟩ := accepted
    have slot₁ := (callerStore (by decide : 0 ≠ 31) first).2.1
    have slot₂ := (callerStore (by decide : 0 ≠ 31) second).2.1
    intro q outside
    rw [outsideWord snap.toValid slot₂ y q outside, outsideWord snap.toValid slot₁ x q outside]
  · cases bytes

private theorem preserve (ops : List Instr) (snap : Snapshot c s m p)
    (ok : replay c p ops s m = some (u, n)) : Snapshot c u n p ∧ Outside p m n := by
  induction ops generalizing m s with
  | nil =>
    cases ok
    exact ⟨snap, fun _ _ => rfl⟩
  | cons op ops ih =>
    simp only [replay, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨_, one, _, two, tail⟩ := ok
    obtain ⟨next, front⟩ := preserveStep snap one two
    obtain ⟨last, back⟩ := ih next tail
    exact ⟨last, fun q h => (back q h).trans (front q h)⟩

private theorem result (rep : Represents n p t) (outside : Outside p m n) :
    n = writeFields m p t slots ∧ Represents n p t ∧ readTotals n p = some t ∧ Outside p m n := by
  obtain ⟨canonical, _, same⟩ := orderedWriteback rep.toValid m t (List.Perm.refl slots)
  refine ⟨?_, rep, rep.read, outside⟩
  funext q
  by_cases inside : (totalsArea p).contains q
  · change p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + 96 at inside
    let i := q.toNat - p.toNat
    have hi : i < 96 := by unfold i; omega
    have eq : offset p i = q := BitVec.eq_of_toNat_eq
      ((rep.toValid.address hi).trans (Nat.add_sub_of_le inside.1))
    rw [← eq, rep.bytes i hi, canonical.bytes i hi]
  · exact (outside q inside).trans (same q inside).symm

/-- For any accepted incoming CPU and completed store bank, the physical
memory is exactly the canonical record update. No form of the incoming
registers is assumed beyond scalar availability checked by execute. -/
theorem exactWriteback (snap : Snapshot c s m p) (ok : execute image c s p m = some (u, n))
    (complete : totalsAt c u.stores = some t) :
    n = writeFields m p t slots ∧ Represents n p t ∧ readTotals n p = some t ∧ Outside p m n := by
  unfold execute at ok
  rw [linkedBlock, Option.bind_some] at ok
  obtain ⟨after, outside⟩ := preserve _ snap ok
  have rep := bankReadback after complete
  exact result rep outside

/-- Every input memory at a valid base admits a successful physical
writeback from the live register assignment, including a partial prefix. -/
theorem liveWriteback (valid : Valid p) (c : Context) (s : CPU) (t : Totals) (m : Memory) :
    ∃ u n, execute image c (live s t) p m = some (u, n) ∧
      totalsAt c u.stores = some t ∧ Represents n p t ∧ readTotals n p = some t ∧ Outside p m n := by
  obtain ⟨u, ok, _, _, bank⟩ := liveTransfers c s t p m
  obtain ⟨rep, read, same⟩ := orderedWriteback valid m t (List.Perm.refl slots)
  exact ⟨u, _, ok, bank, rep, read, same⟩


-- The return suffix moves the accepted count into x0, restores the
-- callee-saved registers including LR, leaves the frame and executes RET.
private inductive Restore : Instr → Prop where
  | move : Restore (.mov 0 8)
  | reload (a b k : Nat) : Restore (.pair true a b 31 k)
  | leave : Restore .leave

private theorem restoreCode {pc : Nat} (lo : 279 ≤ pc) (hi : pc < 287) :
    ∃ op, fetch image pc = some op ∧ Restore op := by
  have : pc = 279 ∨ pc = 280 ∨ pc = 281 ∨ pc = 282 ∨
      pc = 283 ∨ pc = 284 ∨ pc = 285 ∨ pc = 286 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_, rfl, .move⟩
  · exact ⟨_, rfl, .reload 29 30 96⟩
  · exact ⟨_, rfl, .reload 20 19 80⟩
  · exact ⟨_, rfl, .reload 22 21 64⟩
  · exact ⟨_, rfl, .reload 24 23 48⟩
  · exact ⟨_, rfl, .reload 26 25 32⟩
  · exact ⟨_, rfl, .reload 28 27 16⟩
  · exact ⟨_, rfl, .leave⟩

private theorem restoreBank {op : Instr} (kind : Restore op)
    (ok : transfer c s op = some u) : u.stores = s.stores ∧ u.stored = s.stored := by
  cases kind with
  | move =>
    simp only [transfer] at ok
    split at ok
    · cases ok
    · cases ok
      exact ⟨rfl, rfl⟩
  | reload =>
    simp only [transfer, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨_, _, _, _, rfl⟩ := ok
    exact ⟨rfl, rfl⟩
  | leave =>
    simp only [transfer, frameChange, bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, _, rfl⟩ := ok
    exact ⟨rfl, rfl⟩

private theorem returned {pc fuel : Nat} {out : Outcome Totals} (snap : Snapshot c s m p)
    (lo : 279 ≤ pc) (hi : pc ≤ 287) (ok : run (fetch image) c fuel pc s = some (.ret out)) :
    Represents m p out.totals := by
  induction fuel generalizing pc s with
  | zero => cases ok
  | succ fuel ih =>
    by_cases last : pc = 287
    · subst pc
      rw [run, show fetch image 287 = some .ret from rfl] at ok
      exact (finishReadback snap ok).1
    obtain ⟨op, fetchOp, kind⟩ := restoreCode lo (by omega)
    have skip : (pc + 1 == s.layout.loopPC) = false := by
      have bound : s.layout.loopPC ≤ 64 := by cases s.layout <;> decide
      exact beq_eq_false_iff_ne.mpr (by omega)
    have next : run (fetch image) c (fuel + 1) pc s =
        (transfer c s op).bind (run (fetch image) c fuel (pc + 1)) := by
      rw [run, fetchOp]
      cases kind <;> simp only [skip, Bool.false_eq_true, if_false] <;> rfl
    rw [next, Option.bind_eq_some_iff] at ok
    obtain ⟨u, one, rest⟩ := ok
    obtain ⟨bank, dirty⟩ := restoreBank kind one
    exact ih (snap.preserve bank dirty (fun _ _ => rfl)) (by omega) (by omega) rest

def throughReturn (words : List Nat) (c : Context) (s : CPU) (p : Word) (m : Memory) :
    Option (Exit Totals × Memory) := do
  let (u, n) ← execute words c s p m
  return (← run (fetch words) c 9 279 u, n)

/-- The actual RET supplies the returned totals. Neither completion of
the store bank nor agreement with an independently chosen record is a premise. -/
theorem returnedBytes {out : Outcome Totals} (snap : Snapshot c s m p)
    (ok : throughReturn image c s p m = some (.ret out, n)) :
    n = writeFields m p out.totals slots ∧ Represents n p out.totals ∧
    readTotals n p = some out.totals ∧ Outside p m n := by
  simp only [throughReturn, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨⟨u, mem⟩, blockOk, e, done, eq⟩ := ok
  cases eq
  unfold execute at blockOk
  rw [linkedBlock, Option.bind_some] at blockOk
  obtain ⟨after, outside⟩ := preserve _ snap blockOk
  exact result (returned after (by decide) (by decide) done) outside

/-- A canonical live assignment for each outcome with a byte-sized code. -/
def returnState (out : Outcome Totals) (small : out.code < 256) : CPU :=
  live {
    x := fun k => match k with
      | 1 => .status out.code small
      | 8 => .word out.accepted
      | _ => .unknown
    stack := fun off => match savedSlots.lookup off with
      | some j => .saved j
      | none => .unknown
  } out.totals

/-- Plain execution and execution with concrete writes both reach RET,
with the same accepted count, status and twelve return words. -/
theorem liveReturn (c : Context) (out : Outcome Totals) (small : out.code < 256)
    (p : Word) (m : Memory) :
    run (fetch image) c 16 272 (returnState out small) = some (.ret out) ∧
    throughReturn image c (returnState out small) p m =
      some (.ret out, writeFields m p out.totals slots) := by
  exact ⟨rfl, rfl⟩

-- A duplicate destination is rejected by the machine store bank. Replacing
-- the spill reload with a load from an uninitialized slot is also rejected.
example (c : Context) (p : Word) (m : Memory) (t : Totals) :
    execute (image.set 273 0xa9003c0e) c (live abi t) p m = none := by rfl
example (c : Context) (p : Word) (m : Memory) (t : Totals) :
    execute (image.set 277 0xf94003e9) c (live abi t) p m = none := by rfl

-- Omitting the saved LR by loading the wrong frame pair fails the ABI check.
example (c : Context) (out : Outcome Totals) (small : out.code < 256)
    (p : Word) (m : Memory) :
    throughReturn (image.set 280 0xa9457bfd) c (returnState out small) p m = none := by rfl

#print axioms onlyCallerStores
#print axioms linkedBlock
#print axioms liveTransfers
#print axioms exactWriteback
#print axioms liveWriteback
#print axioms returnedBytes
#print axioms liveReturn
end NiuePay.A64.Room.Writeback
