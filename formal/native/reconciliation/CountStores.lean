import CountMachine
import GroupedWriteback

/-!
The Count symbol ends with a six-pair store block and nine instructions
through RET. We locate those stores in the new image and compare every
decoded instruction in the block with the earlier Grouped implementation.
These are block-level results. Establishing that each returning path reaches
word 284 with the required live registers is a separate obligation. The
malformed-shape path can enter the restore suffix without executing a store.
-/
namespace NiuePay.A64.Count.Writeback
open NiuePay.Batch ColumnMemory RecordMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- A decode failure invalidates the inventory. Exclude only SP-relative
stores to the private frame. -/
def callerSites : Nat → List Nat → Option (List Nat)
  | _, [] => some []
  | pc, w :: ws => do
    let op ← decodeCount pc w
    let rest ← callerSites (pc + 1) ws
    match op with
    | .old (.base (.memory false _ a _)) | .old (.base (.pair false _ _ a _)) =>
      return if a == 31 then rest else pc :: rest
    | _ => return rest

theorem onlyCallerStores :
    callerSites 0 image = some [284, 285, 286, 287, 288, 289] := by rfl

def base (words : List Nat) (pc : Nat) : Option Instr := do
  let .old (.base op) ← decodeCount pc (← words[pc]?) | none
  return op

def block (words : List Nat) : Option (List Instr) :=
  (List.range 6).mapM fun i => base words (284 + i)

theorem linkedBlock : block image = Grouped.Writeback.block Grouped.image := by rfl

/-- Word identity includes all restores, the frame exit and RET. Grouped
has further cold paths after its RET. Count ends at this return. -/
theorem linkedTail : image.drop 284 = (Grouped.image.drop 202).take 15 := by rfl

private def straight : Option Instr → Bool
  | some (.pair ..) | some (.mov ..) | some .leave128 | some .ret => true
  | _ => false

-- Compare at each image's own PC. Raw word identity alone would be
-- insufficient for a branch, PC-relative instruction or failed decode.
private theorem decoded : ∀ i : Fin 15,
    base image (284 + i.val) = fetch Grouped.image (202 + i.val) ∧
    straight (base image (284 + i.val)) = true := by decide +kernel

/-- Any suffix, including a run starting after the stores, agrees for
arbitrary register contents and every fuel bound through this RET. -/
theorem relocated (c : Context) (i fuel : Nat) (bound : i + fuel ≤ 15) (s : CPU) :
    run (base image) c fuel (284 + i) s =
    run (fetch Grouped.image) c fuel (202 + i) s := by
  induction fuel generalizing i s with
  | zero => rfl
  | succ fuel ih =>
    have same : base image (284 + i) = fetch Grouped.image (202 + i) :=
      (decoded ⟨i, by omega⟩).1
    have kind : straight (base image (284 + i)) = true := (decoded ⟨i, by omega⟩).2
    have low : s.layout.loopPC ≤ 64 := by cases s.layout <;> decide
    have left : (284 + i + 1 == s.layout.loopPC) = false :=
      beq_eq_false_iff_ne.mpr (by omega)
    have right : (202 + i + 1 == s.layout.loopPC) = false :=
      beq_eq_false_iff_ne.mpr (by omega)
    have step (t : CPU) : run (base image) c fuel (284 + i + 1) t =
        run (fetch Grouped.image) c fuel (202 + i + 1) t :=
      ih (i + 1) (by omega) t
    rw [run, run, ← same]
    generalize base image (284 + i) = op at kind ⊢
    cases op with
    | none => rfl
    | some instr =>
      cases instr <;> try contradiction
      all_goals simp only [left, right, Bool.false_eq_true, if_false, step]

def execute (words : List Nat) (c : Context) (s : CPU) (p : Word) (m : Memory) :=
  (block words).bind fun ops => Room.Writeback.replay c p ops s m

def throughReturn (words : List Nat) (c : Context) (s : CPU) (p : Word) (m : Memory) :
    Option (Exit Totals × Memory) := do
  let (u, n) ← execute words c s p m
  return (← run (base words) c 9 290 u, n)

private theorem sameWrites : execute image = Grouped.Writeback.execute Grouped.image := by
  unfold execute Grouped.Writeback.execute
  rw [linkedBlock]

private theorem sameReturn : throughReturn image =
    Grouped.Writeback.throughReturn Grouped.image := by
  funext c s p m
  have suffix (u : CPU) : run (base image) c 9 290 u =
      run (fetch Grouped.image) c 9 208 u := relocated c 6 9 (by decide) u
  simp only [throughReturn, Grouped.Writeback.throughReturn, sameWrites, suffix]

variable {c : Context} {p : Word} {m n : Memory} {s u : CPU} {t : Totals}

theorem completeBank (ok : execute image c s p m = some (u, n)) :
    ∃ t, n = writeFields m p t slots ∧ u.stored = true ∧ totalsAt c u.stores = some t := by
  rw [sameWrites] at ok
  exact Grouped.Writeback.completeBank ok

theorem exactWriteback (valid : Valid p) (ok : execute image c s p m = some (u, n))
    (complete : totalsAt c u.stores = some t) :
    n = writeFields m p t slots ∧ Represents n p t ∧ readTotals n p = some t ∧
      Room.Writeback.Outside p m n := by
  rw [sameWrites] at ok
  exact Grouped.Writeback.exactWriteback valid ok complete

/-- The replayed block and RET determine all twelve fields. The snapshot
ties the caller address to the incoming byte memory. -/
theorem returnedBytes {out : Outcome Totals} (snap : Snapshot c s m p)
    (ok : throughReturn image c s p m = some (.ret out, n)) :
    n = writeFields m p out.totals slots ∧ Represents n p out.totals ∧
    readTotals n p = some out.totals ∧ Room.Writeback.Outside p m n := by
  rw [sameReturn] at ok
  exact Grouped.Writeback.returnedBytes snap ok

/-- A live assignment suffices for the full block, from the first pair
through RET. It supplies the accepted prefix and byte-sized status. -/
theorem liveReturn (c : Context) (out : Outcome Totals) (small : out.code < 256)
    (p : Word) (m : Memory) :
    run (base image) c 15 284 (Grouped.Writeback.returnState out small) = some (.ret out) ∧
    throughReturn image c (Grouped.Writeback.returnState out small) p m =
      some (.ret out, writeFields m p out.totals slots) := by
  have start (s : CPU) : run (base image) c 15 284 s =
      run (fetch Grouped.image) c 15 202 s := relocated c 0 15 (by decide) s
  rw [start, sameReturn]
  exact Grouped.Writeback.liveReturn c out small p m

-- Redirecting the last pair beyond the record fails. Exchanging its
-- registers instead produces a distinguishable high/low field order.
example (c : Context) (p : Word) (m : Memory) (t : Totals) :
    execute (image.set 289 0xa9061014) c (Grouped.Writeback.live abi t) p m = none := by rfl
example (c : Context) (p : Word) (m : Memory) (t : Totals) :
    ∃ u, execute (image.set 289 0xa9055004) c (Grouped.Writeback.live abi t) p m =
      some (u, writeFields m p {t with pl := t.ph, ph := t.pl} slots) := ⟨_, rfl⟩

-- Restoring LR from the wrong stack pair prevents a successful return.
example (c : Context) (out : Outcome Totals) (small : out.code < 256)
    (p : Word) (m : Memory) :
    throughReturn (image.set 291 0xa9467bfd) c (Grouped.Writeback.returnState out small) p m =
      none := by rfl

#print axioms onlyCallerStores
#print axioms linkedBlock
#print axioms linkedTail
#print axioms relocated
#print axioms completeBank
#print axioms exactWriteback
#print axioms returnedBytes
#print axioms liveReturn
end NiuePay.A64.Count.Writeback
