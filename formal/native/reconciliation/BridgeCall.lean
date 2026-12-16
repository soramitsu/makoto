import BoundaryAdapter
import SpillHandoff

/-!
Replay the bounded caller's relinked adapter and deferred batch in
one memory. The adapter constructs the descriptors. The kernel reads
the supplied memory and replays the ledger and private stack writes
there. Its twelve saved words must agree with its return registers.
The adapter then recovers its own FP and LR from the resulting bytes.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Bridge
open NiuePay.Batch ColumnMemory DescriptorMemory
open AdapterGuard (ready input)
open View480 (call slice)
open Physical.Handoff (incoming readBank)
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000
set_option format.width 200

/-- The adapter does not assign X19 through X28. Check the word at
the relocated BL site too. The kernel has its own restore check. -/
theorem destinations : Boundary.Image.adapter.all Preserve.safeWord = true := by rfl

theorem retains {w : Nat} {ds : List Nat} {r : Nat}
    (mem : w ∈ Boundary.Image.adapter) (ok : Preserve.destinations w = some ds)
    (lo : 19 ≤ r) (hi : r ≤ 28) : r ∉ ds := by
  have good := List.all_eq_true.mp destinations w mem
  rw [Preserve.safeWord,ok] at good
  intro bad
  have outside := List.all_eq_true.mp good r bad
  simp only [Bool.or_eq_true,decide_eq_true_eq] at outside
  omega

def live (y : Regs) (slide : Word) (out : Outcome Totals) :=
  Returning.regs y (stack y) (slide + 0x10000767c) out

abbrev resume := Handoff.resume

theorem saved (y : Regs) (slide : Word) (out : Outcome Totals) (r : Nat)
    (lo : 19 ≤ r) (hi : r ≤ 28) : live y slide out r = y r := by
  rw [live,Physical.Handoff.liveBank _ _ _ _ _ lo (by omega)]
  rw [incoming,if_neg (by omega),if_neg (by omega)]

def run (slide : Word) (y : Regs) (m : Memory) (unknown : Nat → Nat → Word) :
    Option (AdapterExit.Return × Regs × Memory) := do
  let a ← Boundary.send slide y m
  if a.pc = slide + 0x100039618 ∧ Boundary.Image.adapter.all Preserve.safeWord = true then
    let mem := a.args.mem
    let x := call a.args
    let n ← Bytes.readLengths mem x
    let s ← Bytes.readOpening mem x
    let last ← Spill.execute mem x n s (incoming y a.args.fp a.lr) unknown
    let z ← Returning.restore n s (fun j => Bytes.fetch mem x j) y a.args.sp a.lr
    if readBank x last z then
      let ret ← Boundary.resume slide z last
      return (ret,z,last)
    else none
  else none

variable {y : Regs} {b : Bases} {n : Lengths} {m post : Memory} {rows : List Row} {t : Totals}

/-- The adapter uses 160 bytes below the caller SP. The batch can
change a further 144 below that, and the 96-byte ledger. -/
theorem footprint (f : Frame y)
    (writes : Bytes.Writes (delivered (ready y n) m b).mem post
      (call (delivered (ready y n) m b))) (q : Word)
    (outside : q.toNat < (y 31).toNat - 304 ∨ (y 31).toNat ≤ q.toNat)
    (away : ¬(totalsArea (y 0)).contains q) : post q = m q := by
  have height : (stack y).toNat + 160 = (y 31).toNat := f.fit
  have frame : Frame (ready y n) := ⟨f.room,f.aligned⟩
  refine Eq.trans ?_ (outsideFrame (m := m) (b := b) frame q ?_)
  · apply Classical.byContradiction
    intro changed
    rcases writes q changed with hit | hit
    · exact away hit
    · change (stack y).toNat - 144 ≤ q.toNat ∧ q.toNat < (stack y).toNat at hit
      omega
  · change ¬((stack y).toNat ≤ q.toNat ∧ q.toNat < (stack y).toNat + 160)
    omega

private theorem composed {a : Arguments} {out : Outcome Totals}
    {slide : Word} {unknown : Nat → Nat → Word}
    (sent : Boundary.send slide y m = some ⟨a,slide + 0x100039618,slide + 0x10000767c⟩)
    (lens : Bytes.readLengths a.mem (call a) = some n)
    (opening : Bytes.readOpening a.mem (call a) = some t)
    (replay : Spill.execute a.mem (call a) n t
      (incoming y a.fp (slide + 0x10000767c)) unknown = some post)
    (restored : Returning.restore n t (fun j => Bytes.fetch a.mem (call a) j)
      y a.sp (slide + 0x10000767c) = some (live y slide out))
    (checked : readBank (call a) post (live y slide out) = true)
    (back : Boundary.resume slide (live y slide out) post = some (resume y out)) :
    run slide y m unknown = some (resume y out,live y slide out,post) := by
  unfold run
  refine Option.bind_eq_some_iff.mpr ⟨_,sent,?_⟩
  rw [if_pos (And.intro rfl destinations)]
  refine Option.bind_eq_some_iff.mpr ⟨_,lens,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,opening,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,replay,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,restored,?_⟩
  rw [if_pos checked]
  exact Option.bind_eq_some_iff.mpr ⟨_,back,rfl⟩

theorem invoke (f : Frame y) (v : Columns (input y) m b n)
    (sep : (area y).separate (totalsArea (y 0))) (range : validRange n (y 2) (y 3))
    (view : Bytes.View (delivered (ready y n) m b).mem
      (call (delivered (ready y n) m b)) (slice y b rows))
    (rep : RecordMemory.Represents m (y 0) t) (slide : Word) (unknown : Nat → Nat → Word) :
    ∃ out post, run slide y m unknown = some (resume y out,live y slide out,post) ∧
      RecordMemory.Represents post (y 0) out.totals ∧
      (∀ q : Word, (q.toNat < (y 31).toNat - 304 ∨ (y 31).toNat ≤ q.toNat) →
        ¬(totalsArea (y 0)).contains q → post q = m q) ∧
      Linked.call (sliceLengths (y 3 - y 2)) t (selection rows (y 2) (y 3)) = some out ∧
      BatchPost (sliceLengths (y 3 - y 2)) t (selection rows (y 2) (y 3)) out := by
  let a := delivered (ready y n) m b
  let lr := slide + 0x10000767c
  have sent := (Boundary.guard f v slide).trans (if_pos range)
  have frame : Frame (ready y n) := ⟨f.room,f.aligned⟩
  have initial : RecordMemory.Represents a.mem a.totals t :=
    (AdapterCall.inputs (x := ready y n) frame rep sep b).2
  have opening := Record.opening (x := call a) initial
  obtain ⟨out,actual,linked,contract,_⟩ :=
    Linked.bytes view t opening (fun _ => a.mem) (fun _ _ => Spill.idle _ _)
  obtain ⟨post,replay,⟨read,bank⟩,writes⟩ :=
    Spill.batch view opening actual (incoming y a.fp lr) unknown
  have image := Record.image (x := call a) (m := post) initial.toValid read (fun _ _ => rfl)
  have result : RecordMemory.Represents post a.totals out.totals := by
    rw [image]
    exact (RecordMemory.orderedWriteback initial.toValid post out.totals
      (List.Perm.refl RecordMemory.slots)).1
  have restored := Returning.restored view opening actual y a.sp lr
  have checked : readBank (call a) post (live y slide out) = true :=
    Physical.Handoff.bank (x := call a) (y := y) (lr := lr) bank out
  have back := Boundary.restored f v range sep writes slide (live y slide out) rfl rfl
  rw [View480.selected b rows range] at linked contract
  exact ⟨out,post,composed (a := a) sent (Bytes.lengthsEq view) (Bytes.openingEq view opening)
    replay restored checked back,result,footprint f writes,linked,contract⟩

#print axioms destinations
#print axioms retains
#print axioms saved
#print axioms footprint
#print axioms invoke
end NiuePay.A64.Deferred.Capture.Projection.Bridge
