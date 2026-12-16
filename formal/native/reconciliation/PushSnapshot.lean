import PushSteps
import BoundaryAdapter

/-!
Read the length left by the final push and decode the live byte
prefix in the actual payload memory. The adapter uses the stored kind
length as X3. The header area and ledger share a memory here. The
separate payload memory supplies the logical row snapshot.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Pusher
open NiuePay.Batch ColumnMemory DescriptorMemory
open DeltaStream (shape)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option format.width 200

private theorem decode {m : Memory} {b : Bases} (rows : List Row) (i : Nat)
    (reads : ∀ k r, rows[k]? = some r →
      readRow m b 0 (BitVec.ofNat 64 (i+k)) = some r) :
    recoverRows m b rows.length i = some rows := by
  induction rows generalizing i with
  | nil => rfl
  | cons r rest ih =>
    have head := reads 0 r rfl
    rw [Nat.add_zero] at head
    have tail := ih (i+1) (by
      intro k row found
      rw [show i+1+k = i+(k+1) by omega]
      exact reads (k+1) row (by simpa using found))
    rw [List.length_cons,recoverRows,head]
    simp only [Option.bind_eq_bind,Option.bind_some,tail]
    rfl

variable {u : Buffers} {p : Word} {b : Bases} {old v : Vectors} {rs : List Receipt}

theorem snapshot (ready : Ready u p v b) (state : Reused old v rs) (a : Allocated old b)
    (fits : ∀ c, c < 8 → rs.length ≤ (old c).cap) (small : rs.length ≤ 65535) :
    read64 u.head (offset p 16) = some (BitVec.ofNat 64 rs.length) ∧
    recoverRows u.data b rs.length 0 = some (rs.map project) := by
  constructor
  · have n := (before ready.1 (increment v) 0 (by decide)).1
    rw [state.size 0 (by decide)] at n
    exact n
  · have backing := exposed state a ready.2.1 fits small
    have size : (BitVec.ofNat 64 rs.length).toNat = rs.length := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have range : validRange (shape rs.length) 0 (BitVec.ofNat 64 rs.length) := by
      refine ⟨Nat.zero_le _,?_,Nat.le_refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      rw [size]
      omega
    rw [← List.length_map (f := project) (as := rs)]
    apply decode
    intro k row found
    have bound := (List.getElem?_eq_some_iff.mp found).choose
    rw [List.length_map] at bound
    have index : (BitVec.ofNat 64 k).toNat = k := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    obtain ⟨r,h⟩ := selectedRow (j := BitVec.ofNat 64 k) backing range (by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr range.1),index,size,
        show (0 : Word).toNat = 0 by rfl,Nat.sub_zero]
      exact bound)
    have src := h.source
    rw [index,show (0 : Word).toNat = 0 by rfl,Nat.zero_add,found] at src
    rw [Nat.zero_add,Option.some.inj src]
    exact h.read

def handoff (slide : Word) (x : Regs) (m : Memory) : Option AdapterCall.Handoff := do
  let n ← read64 m (offset (x 1) 16)
  Boundary.send slide (fun i => if i = 3 then n else x i) m

theorem forwarded {x : Regs} {s : Totals} {len lo : Nat}
    (size : len < 2^64) (active : lo < len) (span : rs.length = upperIndex 65535 len lo - lo)
    (ready : Ready u (x 1) v b) (state : Reused old v rs) (a : Allocated old b)
    (fits : ∀ c, c < 8 → rs.length ≤ (old c).cap) (frame : Frame x)
    (apart : (ClosureMemory.vectorArea (x 1)).separate (area x)) (start : x 2 = 0)
    (rep : RecordMemory.Represents u.head (x 0) s)
    (sep : (area x).separate (totalsArea (x 0))) (slide : Word) :
    read64 u.head (offset (x 1) 16) =
      some (Boundary.count Boundary.fixed (Boundary.reg len) (Boundary.reg lo)) ∧
    recoverRows u.data b rs.length 0 = some (rs.map project) ∧
    ∃ args, handoff slide x u.head = some ⟨args,slide + 0x100039618,slide + 0x10000767c⟩ ∧
      AdapterCall.lengths args = some (shape rs.length) ∧
      RecordMemory.Represents args.mem args.totals s := by
  have small : rs.length ≤ 65535 := by unfold upperIndex at span; omega
  obtain ⟨load,rows⟩ := snapshot ready state a fits small
  let y : Regs := fun i => if i = 3 then BitVec.ofNat 64 rs.length else x i
  have fy : Frame y := ⟨frame.room,frame.aligned⟩
  have cols := adapter (x := y) ready.1 state.size apart
  rw [span] at cols
  obtain ⟨args,count,sent,lengths,ledger⟩ :=
    Boundary.forwarded size active fy cols start load rep sep slide
  rw [← span] at lengths
  refine ⟨load.trans (congrArg some count),rows,args,?_,lengths,ledger⟩
  rw [handoff,load]
  exact sent

#print axioms snapshot
#print axioms forwarded
end NiuePay.A64.Deferred.Capture.Projection.Pusher
