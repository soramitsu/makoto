import SpillBatch
import SpillAdapter

/-!
The adapter passes the descriptor pointers and the twelve live ABI
words. Replay the record and private-frame operations in instruction
order, then reload the adapter saves from the final memory.
-/
namespace NiuePay.A64.Deferred.Physical.Handoff
open NiuePay.Batch ColumnMemory ClosureFrame
open ClosureMemory (Header)
open DescriptorMemory (stack delivered)
open AdapterGuard (ready)
open View480 (call slice)
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000

abbrev live := NiuePay.A64.Deferred.Handoff.live
abbrev resume := NiuePay.A64.Deferred.Handoff.resume

def incoming (y : Regs) (fp lr : Word) : Regs := fun r =>
  if r = 29 then fp else if r = 30 then lr else y r

theorem liveBank (y : Regs) (sp lr : Word) (out : Outcome Totals)
    (r : Nat) (lo : 19 ≤ r) (hi : r ≤ 30) :
    Returning.regs y sp lr out r = incoming y (sp+144) lr r := by
  rw [Returning.regs, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨lo,hi⟩]
  rfl

/-- Compare the returning live bank against all twelve slots in
the private area. This is a consistency check of the interpreter. -/
def readBank (x : Bytes.Call) (m : Memory) (z : Regs) : Bool :=
  saves.all fun p => Bytes.read64 m (Bytes.offset (x.sp - 144) p.1) == some (z p.2)

theorem bank {x : Bytes.Call} {m : Memory} {y : Regs} {lr : Word}
    (agrees : Spill.Saved x m (incoming y (x.sp + 144) lr)) (out : Outcome Totals) :
    readBank x m (Returning.regs y x.sp lr out) = true := by
  apply List.all_eq_true.mpr
  intro p h
  obtain ⟨_,_,lo,hi⟩ := Spill.savedLayout p h
  exact beq_iff_eq.mpr ((agrees p h).trans (congrArg some (liveBank y x.sp lr out p.2 lo hi).symm))

/-- Returning through the right continuation is part of success. The
callee observes only the descriptors, registers and bytes in the handoff. -/
def perform (slide : Word) (y : Regs) (m : Memory) (unknown : Nat → Nat → Word) :
    Option (AdapterExit.Return × Regs × Memory) := do
  let a ← AdapterCall.handoff slide y m
  if a.pc = slide + AdapterCall.batch ∧ AdapterCall.image.all Preserve.safeWord = true then
    let mem := a.args.mem
    let x := call a.args
    let n ← Bytes.readLengths mem x
    let s ← Bytes.readOpening mem x
    let read := fun j => Bytes.fetch mem x j
    let last ← Spill.execute mem x n s (incoming y a.args.fp a.lr) unknown
    let z ← Returning.restore n s read y a.args.sp a.lr
    if readBank x last z then
      let ret ← AdapterCall.resumeAt slide (z 30) z last
      return (ret, z, last)
    else none
  else none

variable {x y : Regs} {cols : Word} {b : Bases} {n : Lengths}
  {m z : Memory} {rows : List Row} {t : Totals}

def Changes (x : Regs) (m post : Memory) :=
  ∀ q, q.toNat < (View480.space x).base.toNat ∨
    (sp x).toNat + 96 ≤ q.toNat → post q = m q

private theorem composed {a : DescriptorMemory.Arguments} {out : Outcome Totals}
    {slide : Word} {unknown : Nat → Nat → Word}
    (sent : AdapterCall.handoff slide y m = some
      ⟨a, slide + AdapterCall.batch, slide + (AdapterCall.start + 72*4)⟩)
    (lens : Bytes.readLengths a.mem (call a) = some n)
    (opening : Bytes.readOpening a.mem (call a) = some t)
    (replay : Spill.execute a.mem (call a) n t
      (incoming y a.fp (slide + (AdapterCall.start + 72*4))) unknown = some z)
    (restored : Returning.restore n t (fun j => Bytes.fetch a.mem (call a) j)
      y a.sp (slide + (AdapterCall.start + 72*4)) = some (live y slide out))
    (checked : readBank (call a) z (live y slide out) = true)
    (back : AdapterCall.resumeAt slide (slide + (AdapterCall.start + 72*4))
        (live y slide out) z = some (resume y out)) :
    perform slide y m unknown = some (resume y out, live y slide out, z) := by
  unfold perform
  refine Option.bind_eq_some_iff.mpr ⟨_, sent, ?_⟩
  rw [if_pos (And.intro rfl Preserve.adapter)]
  refine Option.bind_eq_some_iff.mpr ⟨_, lens, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_, opening, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_, replay, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_, restored, ?_⟩
  rw [if_pos checked]
  exact Option.bind_eq_some_iff.mpr ⟨_, back, rfl⟩

private theorem projected {a : DescriptorMemory.Arguments}
    (view : Bytes.View a.mem (call a) (slice y b rows))
    (initial : RecordMemory.Represents a.mem a.totals t)
    (range : validRange n (y 2) (y 3)) (lr : Word) (unknown : Nat → Nat → Word) :
    let lens := sliceLengths (y 3 - y 2)
    ∃ out post, Bytes.readLengths a.mem (call a) = some lens ∧
      Bytes.readOpening a.mem (call a) = some t ∧
      Bytes.run Linked.entry Linked.fast Linked.slow a.mem (call a) t
        (fun _ => a.mem) = some out ∧
      Spill.execute a.mem (call a) lens t (incoming y a.fp lr) unknown = some post ∧
      RecordMemory.Represents post a.totals out.totals ∧
      Spill.Saved (call a) post (incoming y a.fp lr) ∧
      Bytes.Writes a.mem post (call a) ∧
      Linked.call lens t (selection rows (y 2) (y 3)) = some out ∧
      BatchPost lens t (selection rows (y 2) (y 3)) out := by
  have opening := Record.opening (x := call a) initial
  obtain ⟨out, actual, linked, contract, _⟩ :=
    Linked.bytes view t opening (fun _ => a.mem) (fun _ _ => Spill.idle _ _)
  obtain ⟨post, replay, ⟨read, saved⟩, outside⟩ :=
    Spill.batch view opening actual (incoming y a.fp lr) unknown
  have exactImage := Record.image (x := call a) (m := post) initial.toValid read (fun _ _ => rfl)
  have result : RecordMemory.Represents post a.totals out.totals := by
    rw [exactImage]
    exact (RecordMemory.orderedWriteback initial.toValid post out.totals
      (List.Perm.refl RecordMemory.slots)).1
  rw [View480.selected b rows range] at linked contract
  exact ⟨out, post, Bytes.lengthsEq view, Bytes.openingEq view opening, actual,
    replay, result, saved, outside, linked, contract⟩

theorem one (p : View480.Private x cols b n) (hdr : Header m cols b n)
    (source : Backing m b n rows) (st : y 31 = sp x) (record : y 0 = sp x) (ref : y 1 = cols)
    (rep : RecordMemory.Represents m (sp x) t) (range : validRange n (y 2) (y 3))
    (slide : Word) (unknown : Nat → Nat → Word) :
    ∃ out post, perform slide y m unknown = some (resume y out, live y slide out, post) ∧
      RecordMemory.Represents post (sp x) out.totals ∧ Changes x m post ∧
      Linked.call (sliceLengths (y 3 - y 2)) t (selection rows (y 2) (y 3)) = some out ∧
      BatchPost (sliceLengths (y 3 - y 2)) t (selection rows (y 2) (y 3)) out := by
  have input : RecordMemory.Represents m (y 0) t := by rw [record]; exact rep
  obtain ⟨f, v, sep, _⟩ := ClosureMemory.launch p.prior hdr st record ref
  obtain ⟨branch, built, view, initial⟩ := View480.launch p hdr source st record ref input range
  obtain ⟨_, _, f', v', _⟩ := AdapterGuard.launch f v branch
  let a := delivered (ready y n) m b
  have sent := (AdapterCall.linkedCall f v slide).trans (if_pos range)
  obtain ⟨out, post, lens, opened, actual, replay, result, saved, outside, run, contract⟩ :=
    projected (a := a) view initial range (slide + (AdapterCall.start + 72*4)) unknown
  have back := Spill.returned (out := out) f' v' built sep outside slide
  have updated : RecordMemory.Represents post (sp x) out.totals := by
    rw [← record]
    exact result
  have restored := Returning.restored view (Record.opening (x := call a) initial) actual y
    a.sp (slide + (AdapterCall.start + 72*4))
  have checked : readBank (call a) post (live y slide out) = true :=
    bank (x := call a) (y := y) (lr := slide + (AdapterCall.start + 72*4)) saved out
  refine ⟨out, post, composed (a := a) sent lens opened replay restored checked back, updated, ?_, run, contract⟩
  · intro q h
    have atRecord : (call a).x 0 = sp x := record
    have atStack : stack (ready y n) = ClosureMemory.batchSP x := by
      change y 31 - 160 = _
      rw [st]
      rfl
    have hi : (DescriptorMemory.area (ready y n)).stop = (sp x).toNat := f'.fit.trans
      (congrArg BitVec.toNat st)
    have lo : (DescriptorMemory.area (ready y n)).base = ClosureMemory.batchSP x := atStack
    obtain ⟨lower, bounds, _⟩ := View480.splitStack p
    have away : ¬(DescriptorMemory.area (ready y n)).contains q := by
      unfold Region.contains
      rw [hi, lo]
      omega
    have clean := DescriptorMemory.outsideFrame (m := m) (b := b) f' q away
    have postEq : post q = a.mem q := by
      apply Classical.byContradiction
      intro diff
      have hit := outside q diff
      have arg : (call a).sp = ClosureMemory.batchSP x := atStack
      rw [arg, atRecord] at hit
      omega
    exact postEq.trans clean

#print axioms liveBank
#print axioms bank
#print axioms one
end NiuePay.A64.Deferred.Physical.Handoff
