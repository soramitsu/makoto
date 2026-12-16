import BridgeRetry
import BridgeExit
import BridgeEdges

/-!
Join the prologue, shared-memory loop and successful epilogue.
The reservation and destruction calls have explicit frame conditions.
The updated ledger and saved bank need protection at these cuts.
Between them their preservation follows from the write proofs.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Bridge
open NiuePay.Batch ColumnMemory DescriptorMemory
open DeltaStream (Report)
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option format.width 200
attribute [local irreducible] execute Exit.run Init.start Edges.reserve

def Saves (sp : Word) (m z : Memory) :=
  ∀ i, i < 96 → z (offset sp (672+i)) = m (offset sp (672+i))

structure Opening (x : Regs) (initial m : Memory) (v : Vectors) (b : Bases) : Prop where
  room : 1072 ≤ (x 31).toNat
  aligned : (x 31).toNat % 16 = 0
  away : ∀ c, c < 8 → (allocation v b c).stop ≤ (x 31).toNat - 1072 ∨
    (x 31).toNat ≤ (b c).toNat
  space : Allocated v b
  nonnull : b 0 ≠ 0
  src : Pusher.LiveHeaders m (receipt (Init.sp x)) v b
  data : Pusher.Mirrors m v b
  ledger : ∀ q, (totalsArea (record (Init.sp x))).contains q → m q = Init.start x initial q
  saved : Saves (Init.sp x) (Init.start x initial) m
  capacity : ∀ c, c < 8 → min 65535 (x 1).toNat ≤ (v c).cap

-- Abstract the scalar setup for the drop call by its established
-- result and live arguments. Control flow is checked by Boundary.
def beforeDrop (x : Regs) (o : Report) : Regs := fun i =>
  if i = 0 then columns (Init.sp x) else
  if i = 19 then Boundary.reg o.code else
  if i = 28 then Boundary.reg o.accepted else Init.bank x i

abbrev Release := Regs → Memory → Regs × Memory

structure Released (x : Regs) (drop : Release) (o : Report) (m : Memory) : Prop where
  bank : let y := beforeDrop x o
    ∀ i, (19 ≤ i ∧ i ≤ 28 ∨ i = 31) → (drop y m).1 i = y i
  ledger : ∀ i, i < 96 → let q := offset (record (Init.sp x)) i
    (drop (beforeDrop x o) m).2 q = m q
  saved : Saves (Init.sp x) m (drop (beforeDrop x o) m).2

def returnTo (x : Regs) (drop : Release) (o : Report) (post : Memory) : Option Exit.Return :=
  let y := (drop (beforeDrop x o) post).1
  let z := (drop (beforeDrop x o) post).2
  if Edges.next (y 19) (y 28) (y 25) = 228 then
    Exit.run ((Boundary.Image.caller.drop 228).take 20) y z
  else none

def normal (x : Regs) (m : Memory) (e : Environment) (g : Generator.State)
    (slot : Refill.Slot) (drop : Release) : Option Exit.Return := do
  let edge ← Edges.reserve m (Init.sp x)
  if edge = 25 then
    let (o,post) ← execute (Init.sp x) e g slot (Init.bank x 21) (Init.bank x 25).toNat m
    returnTo x drop o post
  else none

variable {x : Regs} {initial m post : Memory} {v : Vectors} {b : Bases}
  {drop : Release} {o : Report}

theorem opened (h : Opening x initial m v b) :
    Reserved (Init.sp x) v b m ∧ RecordMemory.Represents m (record (Init.sp x)) Plan.blank ∧
      Edges.reserve m (Init.sp x) = some 25 := by
  have layout := Init.layout x h.room h.aligned h.away
  exact ⟨⟨layout,h.space,h.src,h.data⟩,Init.kept layout h.ledger,
    Edges.valid h.src h.space h.nonnull⟩

theorem check (ok : Released x drop o post)
    (count : o.accepted < 2^64) (byte : o.code < 256) :
    let y := (drop (beforeDrop x o) post).1
    Edges.next (y 19) (y 28) (y 25) = 228 ↔
      Boundary.timed (x 1).toNat o = some o.totals := by
  have bank := ok.bank
  have same : Boundary.reg (x 1).toNat = x 1 := BitVec.eq_of_toNat_eq (Boundary.fits (x 1).isLt)
  have low : (Boundary.reg o.code).toNat % 256 = o.code % 256 := by
    rw [Boundary.fits (by omega)]
  have test := Edges.timed (x 1).isLt count _ low
  rw [same] at test
  dsimp only
  rw [bank 19 (by decide),bank 28 (by decide),bank 25 (by decide)]
  exact test

def Delivered (x : Regs) (z : Exit.Return) (s : Totals) :=
  z.regs 31 = x 31 ∧ z.pc = x 30 ∧ (∀ r, 19 ≤ r → r ≤ 30 → z.regs r = x r) ∧
    RecordMemory.Represents z.mem (x 8) (ClosureFrame.tuple s) ∧
    ClosureFrame.readTuple z.mem (x 8) = some s

theorem returnOK (h : Opening x initial m v b) (ok : Released x drop o post)
    (out : RecordMemory.Valid (x 8))
    (apart : (Region.mk (Init.sp x) 768).separate (totalsArea (x 8)))
    {w : Vectors} (state : State (Init.sp x) w b post o.totals)
    (held : Keep (Init.sp x) m post) (count : o.accepted < 2^64) (byte : o.code < 256)
    (complete : Boundary.timed (x 1).toNat o = some o.totals) :
    ∃ z, returnTo x drop o post = some z ∧ Delivered x z o.totals := by
  let y := drop (beforeDrop x o) post
  have st : y.1 31 = Init.sp x := ok.bank 31 (by decide)
  have dst : y.1 20 = x 8 := ok.bank 20 (by decide)
  have saves : Saves (Init.sp x) (Init.start x initial) y.2 := by
    intro i hi
    exact (ok.saved i hi).trans
      ((held (672+i) (by omega) (by omega)).trans (h.saved i hi))
  obtain ⟨z,ran,stack,pc,regs,rep,read,_⟩ :=
    Exit.result state initial out apart st dst ok.ledger saves
  refine ⟨z,?_,stack,pc,regs,rep,read⟩
  unfold returnTo
  rw [if_pos ((check ok count byte).mpr complete)]
  exact ran

theorem observed (h : Opening x initial m v b) (drop : Release) (e : Environment)
    (g : Generator.State) (slot : Refill.Slot)
    (ran : execute (Init.sp x) e g slot (x 0) (x 1).toNat m = some (o,post)) :
    normal x m e g slot drop = returnTo x drop o post := by
  rw [normal,(opened h).2.2]
  simp only [Option.bind_eq_bind,Option.bind_some,if_true]
  change (execute (Init.sp x) e g slot (x 0) (x 1).toNat m).bind _ = _
  rw [ran]
  rfl

#print axioms opened
#print axioms check
#print axioms returnOK
#print axioms observed
end NiuePay.A64.Deferred.Capture.Projection.Bridge
