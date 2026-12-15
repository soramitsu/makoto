import DeferredView
import DeferredReturn

/-!
One call through the actual Rust adapter. Both the row reader and the
writeback replay start from the bytes left by descriptor creation.
Return through the adapter only after the batch returns with its frame
and saved registers restored. All adapter writes persist for the next
call. The batch's internal scratch remains in the tagged CPU.
-/
namespace NiuePay.A64.Deferred.Handoff
open NiuePay.Batch ColumnMemory ClosureFrame
open ClosureMemory (Header)
open DescriptorMemory (stack delivered)
open AdapterGuard (ready)
open View480 (call slice)
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000

def live (y : Regs) (slide : Word) (out : Outcome Totals) : Regs :=
  Returning.regs y (stack y) (slide + (AdapterCall.start + 72*4)) out

def resume (y : Regs) (out : Outcome Totals) : AdapterExit.Return :=
  ⟨y 31, y 29, y 30, y 30, out.accepted, BitVec.ofNat 64 out.code⟩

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
    let last ← Output.writeback n s read x mem unknown
    let z ← Returning.restore n s read y a.args.sp a.lr
    let ret ← AdapterCall.resumeAt slide (z 30) z last
    return (ret, z, last)
  else none

variable {x y : Regs} {cols : Word} {b : Bases} {n : Lengths}
  {m z : Memory} {rows : List Row} {t : Totals}

/-- Only the record is changed in the callee's byte projection. In
particular the two saved adapter words above it in the stack layout
are recovered from the same memory as the batch output. -/
private theorem returned {out : Outcome Totals}
    (f : DescriptorMemory.Frame (ready y n))
    (v : DescriptorMemory.Columns (ready y n) m b n)
    (run : DescriptorMemory.execute DescriptorMemory.adapterWords (ready y n) m =
      some (delivered (ready y n) m b))
    (sep : (DescriptorMemory.area y).separate (totalsArea (y 0)))
    (writes : LocalWrites (delivered (ready y n) m b).mem z b n .carry (y 0) (stack y))
    (slide : Word) :
    AdapterCall.resumeAt slide (slide + (AdapterCall.start + 72*4))
        (live y slide out) z = some (resume y out) := by
  unfold AdapterCall.resumeAt
  rw [AdapterCall.endian]
  simp only [bind, Option.bind_some, if_true, (AdapterCall.binding slide).2.2.2]
  exact AdapterExit.returnRegs f v run sep writes (live y slide out) rfl

def Changes (x : Regs) (m post : Memory) :=
  ∀ q, q.toNat < (ClosureMemory.batchSP x).toNat ∨
    (sp x).toNat + 96 ≤ q.toNat → post q = m q

private theorem composed {a : DescriptorMemory.Arguments} {out : Outcome Totals}
    {slide : Word} {unknown : Nat → Nat → Word}
    (sent : AdapterCall.handoff slide y m = some
      ⟨a, slide + AdapterCall.batch, slide + (AdapterCall.start + 72*4)⟩)
    (lens : Bytes.readLengths a.mem (call a) = some n)
    (opening : Bytes.readOpening a.mem (call a) = some t)
    (replay : Output.writeback n t (fun j => Bytes.fetch a.mem (call a) j)
      (call a) a.mem unknown = some z)
    (restored : Returning.restore n t (fun j => Bytes.fetch a.mem (call a) j)
      y a.sp (slide + (AdapterCall.start + 72*4)) = some (live y slide out))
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
  exact Option.bind_eq_some_iff.mpr ⟨_, back, rfl⟩

private theorem projected {a : DescriptorMemory.Arguments}
    (view : Bytes.View a.mem (call a) (slice y b rows))
    (initial : RecordMemory.Represents a.mem a.totals t)
    (range : validRange n (y 2) (y 3)) (unknown : Nat → Nat → Word) :
    let lens := sliceLengths (y 3 - y 2)
    ∃ out post, Bytes.readLengths a.mem (call a) = some lens ∧
      Bytes.readOpening a.mem (call a) = some t ∧
      Bytes.run Linked.entry Linked.fast Linked.slow a.mem (call a) t
        (fun _ => a.mem) = some out ∧
      Output.writeback lens t (fun j => Bytes.fetch a.mem (call a) j)
        (call a) a.mem unknown = some post ∧
      RecordMemory.Represents post a.totals out.totals ∧
      Stores.Outside a.mem post (call a) 0 96 ∧
      Linked.call lens t (selection rows (y 2) (y 3)) = some out ∧
      BatchPost lens t (selection rows (y 2) (y 3)) out := by
  have opening := Record.opening (x := call a) initial
  have still : ∀ j, j < (slice y b rows).count.toNat → Bytes.Writes a.mem a.mem (call a) :=
    fun _ _ _ h => (h rfl).elim
  obtain ⟨out, post, actual, replay, read, outside, contract, _⟩ :=
    Output.batch view opening (fun _ => a.mem) still unknown
  have exactImage := Record.image (x := call a) initial.toValid read outside
  have result : RecordMemory.Represents post a.totals out.totals := by
    rw [exactImage]
    exact (RecordMemory.orderedWriteback initial.toValid a.mem out.totals
      (List.Perm.refl RecordMemory.slots)).1
  have linked := Bytes.agreement Linked.entry Linked.fast Linked.slow Linked.start
    Linked.guarded Linked.checked view t opening (fun _ => a.mem) still
  rw [← Linked.agreement _ _ _ (fun _ => Bytes.size view), actual] at linked
  rw [View480.selected b rows range] at linked contract
  exact ⟨out, post, Bytes.lengthsEq view, Bytes.openingEq view opening, actual,
    replay, result, outside, linked.symm, contract⟩


theorem one (p : View480.Private x cols b n) (hdr : Header m cols b n)
    (source : Backing m b n rows) (st : y 31 = sp x) (record : y 0 = sp x) (ref : y 1 = cols)
    (rep : RecordMemory.Represents m (sp x) t) (range : validRange n (y 2) (y 3))
    (slide : Word) (unknown : Nat → Nat → Word) :
    ∃ out post, perform slide y m unknown = some (resume y out, live y slide out, post) ∧
      RecordMemory.Represents post (sp x) out.totals ∧ Changes x m post ∧
      Linked.call (sliceLengths (y 3 - y 2)) t (selection rows (y 2) (y 3)) = some out ∧
      BatchPost (sliceLengths (y 3 - y 2)) t (selection rows (y 2) (y 3)) out := by
  have input : RecordMemory.Represents m (y 0) t := by rw [record]; exact rep
  obtain ⟨f, v, sep, apart⟩ := ClosureMemory.launch p.prior hdr st record ref
  obtain ⟨branch, built, view, initial⟩ := View480.launch p hdr source st record ref input range
  obtain ⟨_, _, f', v', _⟩ := AdapterGuard.launch f v branch
  let a := delivered (ready y n) m b
  have sent := (AdapterCall.linkedCall f v slide).trans (if_pos range)
  obtain ⟨out, post, lens, opened, actual, replay, result, outside, run, contract⟩ :=
    projected (a := a) view initial range unknown
  have writes : LocalWrites a.mem post b n .carry (y 0) (stack y) := by
    refine ⟨apart, ?_⟩
    intro q diff
    have bound := mt (outside q) diff
    have eq : (call a).x 0 = y 0 := rfl
    rw [eq] at bound
    left
    change (y 0).toNat ≤ q.toNat ∧ q.toNat < (y 0).toNat + 96
    omega
  have back := returned (out := out) f' v' built sep writes slide
  have updated : RecordMemory.Represents post (sp x) out.totals := by
    rw [← record]
    exact result
  have restored := Returning.restored view (Record.opening (x := call a) initial) actual y
    a.sp (slide + (AdapterCall.start + 72*4))
  refine ⟨out, post, composed (a := a) sent lens opened replay restored back, updated, ?_, run, contract⟩
  · intro q h
    have atRecord : (call a).x 0 = sp x := record
    have atStack : stack (ready y n) = ClosureMemory.batchSP x := by
      change y 31 - 160 = _
      rw [st]
      rfl
    have hi : (DescriptorMemory.area (ready y n)).stop = (sp x).toNat := f'.fit.trans
      (congrArg BitVec.toNat st)
    have lo : (DescriptorMemory.area (ready y n)).base = ClosureMemory.batchSP x := atStack
    have bounds := (View480.splitStack p).2.1
    have away : ¬(DescriptorMemory.area (ready y n)).contains q := by
      unfold Region.contains
      rw [hi, lo]
      omega
    have clean := DescriptorMemory.outsideFrame (m := m) (b := b) f' q away
    exact (outside q (by rw [atRecord]; omega)).trans clean

#print axioms one
end NiuePay.A64.Deferred.Handoff
