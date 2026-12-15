import GroupedEntry
import RoomWriteback

/-!
At word 202 the grouped image has all twelve output values in registers.
Each pair updates both the tagged store bank and byte memory. There are
no intervening reads or reloads. A successful replay itself establishes
that the bank is complete, even for an arbitrary incoming CPU.
-/
namespace NiuePay.A64.Grouped.Writeback
open NiuePay.Batch ColumnMemory RecordMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- A failed decode must not hide a possible store. SP-relative transfers
-- access the private frame and are excluded from this caller inventory.
def callerSites : Nat → List Nat → Option (List Nat)
  | _, [] => some []
  | pc, w :: ws => do
    let op ← decodeGrouped pc w
    let rest ← callerSites (pc + 1) ws
    match op with
    | .base (.memory false _ a _) | .base (.pair false _ _ a _) =>
      return if a == 31 then rest else pc :: rest
    | _ => return rest

theorem onlyCallerStores :
    callerSites 0 image = some [202, 203, 204, 205, 206, 207] := by rfl

def block (words : List Nat) : Option (List Instr) :=
  (List.range 6).mapM fun i => do
    let pc := 202 + i
    let .base op ← decodeGrouped pc (← words[pc]?) | none
    return op

theorem linkedBlock : block image = some [
    .pair false 9 13 0 0, .pair false 2 15 0 16, .pair false 7 12 0 32,
    .pair false 6 10 0 48, .pair false 11 16 0 64, .pair false 20 4 0 80] := by rfl

export Room.Writeback (replay effect)
abbrev Outside := Room.Writeback.Outside

def execute (words : List Nat) (c : Context) (s : CPU) (p : Word) (m : Memory) :=
  (block words).bind fun ops => replay c p ops s m

variable {c : Context} {p : Word} {m n : Memory} {s u : CPU} {t : Totals}

/-- All other registers and private frame words remain arbitrary. -/
def live (s : CPU) (t : Totals) : CPU where
  layout := .carry
  frame := true
  flags := s.flags
  stack := s.stack
  x := fun r => match r with
    | 0 => .totals
    | 9 => .word t.m
    | 13 => .word t.sh
    | 2 => .word t.sl
    | 15 => .word t.ch
    | 7 => .word t.cl
    | 12 => .word t.wh
    | 6 => .word t.wl
    | 10 => .word t.p
    | 11 => .word t.qh
    | 16 => .word t.ql
    | 20 => .word t.ph
    | 4 => .word t.pl
    | _ => s.x r

theorem liveTransfers (c : Context) (s : CPU) (t : Totals) (p : Word) (m : Memory) :
    ∃ u, execute image c (live s t) p m = some (u, writeFields m p t slots) ∧
      u.x = (live s t).x ∧ u.stored = true ∧ totalsAt c u.stores = some t := by
  unfold execute
  rw [linkedBlock]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

private theorem consumed {a b k : Nat} {ops : List Instr}
    (ok : replay c p (.pair false a b 0 k :: ops) s m = some (u, n)) :
    ∃ x y next,
      scalar c (s.x a) = some x ∧ scalar c (s.x b) = some y ∧
      next.stores = write (write s.stores k (s.x a)) (k + 8) (s.x b) ∧
      next.stored = true ∧
      replay c p ops next (write64 (write64 m (offset p k) x) (offset p (k+8)) y) =
        some (u, n) := by
  simp only [replay, transfer, effect, bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨next, ⟨_, one, two⟩, _, ⟨x, hx, y, hy, rfl⟩, tail⟩ := ok
  obtain ⟨_, _, _, low, _⟩ := callerStore (by decide : 0 ≠ 31) one
  obtain ⟨_, _, _, high, dirty⟩ := callerStore (by decide : 0 ≠ 31) two
  exact ⟨x, y, next, hx, hy, by rw [high, low], dirty, tail⟩

/-- Every accepted sequence writes the full bank. Neither the incoming
register assignment nor a separately supplied record is an assumption. -/
theorem completeBank (ok : execute image c s p m = some (u, n)) :
    ∃ t, n = writeFields m p t slots ∧ u.stored = true ∧ totalsAt c u.stores = some t := by
  unfold execute at ok
  rw [linkedBlock, Option.bind_some] at ok
  obtain ⟨count, sh, s₁, a, b, set₁, _, rest⟩ := consumed ok
  obtain ⟨sl, ch, s₂, d, e, set₂, _, rest⟩ := consumed rest
  obtain ⟨cl, wh, s₃, f, g, set₃, _, rest⟩ := consumed rest
  obtain ⟨wl, paid, s₄, h, i, set₄, _, rest⟩ := consumed rest
  obtain ⟨qh, ql, s₅, j, k, set₅, _, rest⟩ := consumed rest
  obtain ⟨ph, pl, s₆, l, o, set₆, dirty, rest⟩ := consumed rest
  cases rest
  refine ⟨⟨count, sh, sl, ch, cl, wh, wl, paid, qh, ql, ph, pl⟩, rfl, dirty, ?_⟩
  simp [totalsAt, set₆, set₅, set₄, set₃, set₂, set₁, write, a, b, d, e, f, g, h, i, j, k, l, o]

theorem exactWriteback (valid : Valid p) (ok : execute image c s p m = some (u, n))
    (complete : totalsAt c u.stores = some t) :
    n = writeFields m p t slots ∧ Represents n p t ∧ readTotals n p = some t ∧ Outside p m n := by
  obtain ⟨_, rfl, _, got⟩ := completeBank ok
  rw [complete] at got
  cases got
  exact ⟨rfl, orderedWriteback valid m t (List.Perm.refl slots)⟩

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
  | leave : Restore .leave128

private theorem restoreCode {pc : Nat} (lo : 208 ≤ pc) (hi : pc < 216) :
    ∃ op, fetch image pc = some op ∧ Restore op := by
  have : pc = 208 ∨ pc = 209 ∨ pc = 210 ∨ pc = 211 ∨
      pc = 212 ∨ pc = 213 ∨ pc = 214 ∨ pc = 215 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_, rfl, .move⟩
  · exact ⟨_, rfl, .reload 29 30 112⟩
  · exact ⟨_, rfl, .reload 20 19 96⟩
  · exact ⟨_, rfl, .reload 22 21 80⟩
  · exact ⟨_, rfl, .reload 24 23 64⟩
  · exact ⟨_, rfl, .reload 26 25 48⟩
  · exact ⟨_, rfl, .reload 28 27 32⟩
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

private theorem finishTotals {out : Outcome Totals} (dirty : s.stored = true)
    (bank : totalsAt c s.stores = some t) (ok : finish c s = some (.ret out)) :
    out.totals = t := by
  simp only [finish, dirty, if_true, bank, bind, Option.bind_eq_some_iff, Option.pure_def] at ok
  obtain ⟨_, _, body⟩ := ok
  split at body
  case' h_1 => split at body
  all_goals first | cases body | simp only [Option.bind_some] at body
  all_goals
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at body
    obtain ⟨_, _, eq⟩ := body
    cases eq
    rfl

private theorem returned {pc fuel : Nat} {out : Outcome Totals}
    (dirty : s.stored = true) (bank : totalsAt c s.stores = some t)
    (lo : 208 ≤ pc) (hi : pc ≤ 216) (ok : run (fetch image) c fuel pc s = some (.ret out)) :
    out.totals = t := by
  induction fuel generalizing pc s with
  | zero => cases ok
  | succ fuel ih =>
    by_cases last : pc = 216
    · subst pc
      rw [run, show fetch image 216 = some .ret from rfl] at ok
      exact finishTotals dirty bank ok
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
    obtain ⟨keep, status⟩ := restoreBank kind one
    exact ih (status.trans dirty) (by rw [keep, bank]) (by omega) (by omega) rest

def throughReturn (words : List Nat) (c : Context) (s : CPU) (p : Word) (m : Memory) :
    Option (Exit Totals × Memory) := do
  let (u, n) ← execute words c s p m
  return (← run (fetch words) c 9 208 u, n)

/-- The actual RET supplies the returned totals. Neither completion of
the store bank nor agreement with an independently chosen record is a premise. -/
theorem returnedBytes {out : Outcome Totals} (snap : Snapshot c s m p)
    (ok : throughReturn image c s p m = some (.ret out, n)) :
    n = writeFields m p out.totals slots ∧ Represents n p out.totals ∧
    readTotals n p = some out.totals ∧ Outside p m n := by
  simp only [throughReturn, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨⟨u, mem⟩, blockOk, e, done, eq⟩ := ok
  cases eq
  obtain ⟨t, _, dirty, bank⟩ := completeBank blockOk
  rw [returned dirty bank (by decide) (by decide) done]
  exact exactWriteback snap.toValid blockOk bank

/-- A canonical live assignment for each outcome with a byte-sized code. -/
def returnState (out : Outcome Totals) (small : out.code < 256) : CPU :=
  live {
    x := fun k => match k with
      | 1 => .status out.code small
      | 8 => .word out.accepted
      | _ => .unknown
    stack := fun off => match Layout.carry.saved.lookup off with
      | some j => .saved j
      | none => .unknown
  } out.totals

/-- Plain execution and execution with concrete writes both reach RET,
with the same accepted count, status and twelve return words. -/
theorem liveReturn (c : Context) (out : Outcome Totals) (small : out.code < 256)
    (p : Word) (m : Memory) :
    run (fetch image) c 15 202 (returnState out small) = some (.ret out) ∧
    throughReturn image c (returnState out small) p m =
      some (.ret out, writeFields m p out.totals slots) := by
  exact ⟨rfl, rfl⟩

-- Duplicate destinations and stores past the 96-byte record are rejected.
example (c : Context) (p : Word) (m : Memory) (t : Totals) :
    execute (image.set 203 0xa9003c02) c (live abi t) p m = none := by rfl
example (c : Context) (p : Word) (m : Memory) (t : Totals) :
    execute (image.set 207 0xa9061014) c (live abi t) p m = none := by rfl

-- A swapped limb pair still completes but changes physical field order.
example (c : Context) (p : Word) (m : Memory) (t : Totals) :
    ∃ u, execute (image.set 207 0xa9055004) c (live abi t) p m =
      some (u, writeFields m p {t with pl := t.ph, ph := t.pl} slots) := ⟨_, rfl⟩

-- Omitting the saved LR by loading the wrong frame pair fails the ABI check.
example (c : Context) (out : Outcome Totals) (small : out.code < 256)
    (p : Word) (m : Memory) :
    throughReturn (image.set 209 0xa9467bfd) c (returnState out small) p m = none := by rfl

#print axioms onlyCallerStores
#print axioms linkedBlock
#print axioms liveTransfers
#print axioms completeBank
#print axioms exactWriteback
#print axioms liveWriteback
#print axioms returnedBytes
#print axioms liveReturn
end NiuePay.A64.Grouped.Writeback
