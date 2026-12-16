import DescriptorMemory

/-!
The successful Darwin ARM64 Rust adapter continues at word 72. The callee
returns to this site with the requested stack pointer and the result in x0
and x1. It may have modified any part of its own stack and the totals.
These are explicit ABI assumptions. The five instructions below recover
FP and LR from the actual incoming frame bytes before returning to LR.
-/
namespace NiuePay.A64.AdapterExit
open NiuePay.Batch ColumnMemory DescriptorMemory

def returnWords : List Nat := [
  0xaa0003e4, 0xa9497bfd, 0x910283ff, 0xaa0403e0, 0xd65f03c0]

variable {x : Regs} {m mem : Memory} {b : Bases} {n : Lengths} {layout : Layout}

private theorem preserve {p : Word} (f : Frame x)
    (outside : (stack x).toNat + 144 ≤ p.toNat)
    (base : Memory) (keys : List Nat) (data : Nat → Word)
    (limit : ∀ j ∈ keys, j + 8 ≤ 144) :
    keys.foldl (fun z k => write64 z (offset (stack x) k) (data k)) base p = base p := by
  induction keys generalizing base with
  | nil => rfl
  | cons a tail ih =>
    have hi := limit a List.mem_cons_self
    have rest : ∀ j ∈ tail, j + 8 ≤ 144 := fun j hj => limit j (List.mem_cons_of_mem _ hj)
    rw [List.foldl_cons, ih _ rest, write64, f.position (by omega : a < 160), if_neg (by omega)]

private theorem untouched {p : Word} (f : Frame x)
    (outside : (stack x).toNat + 144 ≤ p.toNat) :
    (delivered x m b).mem p = DescriptorMemory.saved x m p := by
  apply preserve f outside
  decide

private theorem retained {k : Nat} (f : Frame x) (lo : 144 ≤ k) (hi : k + 8 ≤ 160)
    (sep : (area x).separate (totalsArea (x 0)))
    (writes : LocalWrites (delivered x m b).mem mem b n layout (x 0) (stack x)) :
    read64 mem (offset (stack x) k) =
      read64 (DescriptorMemory.saved x m) (offset (stack x) k) := by
  have keep (i : Nat) (lt : i < 8) :
      mem (offset (offset (stack x) k) i) =
        DescriptorMemory.saved x m (offset (offset (stack x) k) i) := by
    let p := offset (offset (stack x) k) i
    have pos : p.toNat = (stack x).toNat + (k + i) := by
      have move : p = offset (stack x) (k + i) := by
        simp [p, offset, BitVec.add_assoc, BitVec.ofNat_add]
      rw [move, f.position (by omega)]
    refine Eq.trans ?_ (untouched (m := m) (b := b) f (p := p) (by omega))
    apply Classical.byContradiction
    intro changed
    rcases writes.localize p changed with t | s
    · have apart : (stack x).toNat + 160 ≤ (totalsArea (x 0)).base.toNat ∨
          (totalsArea (x 0)).stop ≤ (stack x).toNat := sep
      unfold Region.contains at t
      omega
    · rw [Region.contains, frameExact writes.frameFit] at s
      omega
  unfold read64
  rw [keep 0 (by decide), keep 1 (by decide), keep 2 (by decide), keep 3 (by decide),
      keep 4 (by decide), keep 5 (by decide), keep 6 (by decide), keep 7 (by decide)]

/-- The descriptor writes stop before the two saved words. Callee writes
stay below the adapter frame or inside a separate totals record. -/
theorem restore (f : Frame x) (sep : (area x).separate (totalsArea (x 0)))
    (writes : LocalWrites (delivered x m b).mem mem b n layout (x 0) (stack x)) :
    read64 mem (offset (stack x) 144) = some (x 29) ∧
    read64 mem (offset (stack x) 152) = some (x 30) := by
  rw [retained (k := 144) f (by decide) (by decide) sep writes,
      retained (k := 152) f (by decide) (by decide) sep writes]
  let a := offset (stack x) 144
  let z := offset (stack x) 152
  let first := write64 m a (x 29)
  have same : offset a 8 = z := by simp [a, z, offset, BitVec.add_assoc]
  have saved : DescriptorMemory.saved x m = write64 first z (x 30) := by
    rw [← same]
    rfl
  have posA : a.toNat = (stack x).toNat + 144 := f.position (by decide)
  have posZ : z.toNat = (stack x).toNat + 152 := f.position (by decide)
  have cap : (stack x).toNat + 160 = (x 31).toNat := f.fit
  have bound := (x 31).isLt
  rw [saved]
  refine ⟨?_, readBack first z (x 30) (by omega)⟩
  apply littleEndian
  intro i lt
  have pos : (offset a i).toNat = a.toNat + i := by
    rw [offset, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega)]
  change write64 first z (x 30) (offset a i) = _
  rw [write64, pos, if_neg (by omega)]
  unfold first
  rw [write64, pos, if_pos (by omega), Nat.add_sub_cancel_left]

structure Return where
  sp : Word
  fp : Word
  lr : Word
  target : Word
  count : Word
  code : Word

private def put (y : Regs) (r : Nat) (value : Word) : Regs :=
  fun k => if k == r then value else y k

/-- Only MOV X, positive-offset LDP X, unshifted ADD immediate and a
terminal RET X are accepted. Register 31 denotes SP in address and
immediate operations. XZR operands are outside this subset. -/
def epilogue : List Nat → Regs → Memory → Option Return
  | [], _, _ => none
  | w :: tail, y, mem =>
    let d := w % 32
    let a := w / 32 % 32
    let b := w / 65536 % 32
    let r := w / 1024 % 32
    let imm := w / 32768 % 128
    if w == 0xaa0003e0 + 65536 * b + d && d != 31 && b != 31 then
      epilogue tail (put y d (y b)) mem
    else if w / 0x400000 == 0xa9400000 / 0x400000 && imm < 64 &&
        d != 31 && r != 31 && d != r then do
      let p := offset (y a) (8 * imm)
      let first ← read64 mem p
      let second ← read64 mem (offset p 8)
      epilogue tail (put (put y d first) r second) mem
    else if w / 0x400000 == 0x91000000 / 0x400000 then
      epilogue tail (put y d (offset (y a) (w / 1024 % 4096))) mem
    else if w == 0xd65f0000 + 32 * a && a != 31 && tail.isEmpty then
      some ⟨y 31, y 29, y 30, y a, y 0, y 1⟩
    else none

private theorem reduction (y : Regs) (mem : Memory) :
    epilogue returnWords y mem = (do
      let fp ← read64 mem (offset (y 31) 144)
      let lr ← read64 mem (offset (offset (y 31) 144) 8)
      return ⟨offset (y 31) 160, fp, lr, lr, y 0, y 1⟩) := by rfl

/-- The post-call register bank is arbitrary except for the restored
stack pointer. The caller observes both return registers unchanged. -/
theorem returnRegs {a : Arguments} (f : Frame x) (v : Columns x m b n)
    (ok : execute adapterWords x m = some a)
    (sep : (area x).separate (totalsArea (x 0)))
    (writes : LocalWrites a.mem mem b n layout (x 0) (stack x))
    (y : Regs) (sp : y 31 = a.sp) :
    epilogue returnWords y mem = some ⟨x 31, x 29, x 30, x 30, y 0, y 1⟩ := by
  rw [prepare f v] at ok
  cases Option.some.inj ok
  change y 31 = stack x at sp
  have same : offset (offset (stack x) 144) 8 = offset (stack x) 152 := by
    simp [offset, BitVec.add_assoc]
  have old : offset (stack x) 160 = x 31 := BitVec.sub_add_cancel _ _
  obtain ⟨fp, lr⟩ := restore f sep writes
  rw [reduction, sp, same, old, fp, lr]
  rfl

def statusBits : Cell → Option Word
  | .literal v | .status v _ => some (BitVec.ofNat 64 v)
  | _ => none

private theorem calleeResult {ctx : Context} {s : CPU} {out : Outcome Totals}
    (ret : finish ctx s = some (.ret out)) :
    scalar ctx (s.x 0) = some out.accepted ∧
      statusBits (s.x 1) = some (BitVec.ofNat 64 out.code) ∧ out.code < 256 := by
  simp only [finish, bind, Option.bind_eq_some_iff] at ret
  obtain ⟨_, _, status⟩ := ret
  split at status <;> try contradiction
  all_goals
    repeat' split at status
    all_goals
      simp only [Option.bind_some, Option.bind_none, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Exit.ret.injEq] at status <;> try contradiction
    all_goals
      first
      | obtain ⟨_, _, _, accepted, rfl⟩ := status
      | obtain ⟨_, accepted, rfl⟩ := status
      simp_all [statusBits]

/-- Connect the existing A64 RET observation to the Rust adapter's own
RET, including nonzero status codes. The three register assumptions are
the ABI interpretation of the post-call SP and two scalar return values. -/
theorem adapterReturn {a : Arguments} (f : Frame x) (v : Columns x m b n)
    (ok : execute adapterWords x m = some a)
    (sep : (area x).separate (totalsArea (x 0)))
    (writes : LocalWrites a.mem mem b n layout (x 0) (stack x))
    {ctx : Context} {s : CPU} {out : Outcome Totals} (ret : finish ctx s = some (.ret out))
    (y : Regs) (sp : y 31 = a.sp) (count : scalar ctx (s.x 0) = some (y 0))
    (code : statusBits (s.x 1) = some (y 1)) :
    out.code < 256 ∧ epilogue returnWords y mem = some
      ⟨x 31, x 29, x 30, x 30, out.accepted, BitVec.ofNat 64 out.code⟩ := by
  obtain ⟨accepted, status, small⟩ := calleeResult ret
  refine ⟨small, ?_⟩
  rw [returnRegs f v ok sep writes y sp, Option.some.inj (count.symm.trans accepted),
      Option.some.inj (code.symm.trans status)]

namespace Controls

-- Deliberately distinguish old FP/LR from the callee's scratch values.
private def before : Regs
  | 31 => 0x2000 | 29 => 0x2800 | 30 => 0x123456789abcdef0 | _ => 0

private def after : Regs
  | 31 => 0x1f60 | 0 => 50000 | 1 => 5 | _ => 11

private def bytes := DescriptorMemory.saved before (fun _ => none)

example : epilogue returnWords after bytes =
    some ⟨0x2000, 0x2800, 0x123456789abcdef0, 0x123456789abcdef0, 50000, 5⟩ := by rfl

-- Copying x1 instead of x0 changes the returned count.
example : (epilogue (returnWords.set 0 0xaa0103e4) after bytes).map Return.count =
    some 5 := by rfl

-- A different RET register keeps the saved LR but changes the actual target.
example : (epilogue (returnWords.set 4 0xd65f03a0) after bytes).map Return.target =
    some 0x2800 := by rfl

-- A misplaced pair load or the missing high byte of LR prevents a return.
example : epilogue (returnWords.set 1 0xa9487bfd) after bytes = none := by rfl
example : epilogue returnWords after (fun p => if p == 0x1fff then none else bytes p) =
    none := by rfl

end Controls

#print axioms restore
#print axioms adapterReturn
end NiuePay.A64.AdapterExit
