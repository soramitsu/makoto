import LifetimeFailureProgram

/-!
Connect the saved register slots to the six words at the start of
scratch. Between the prologue and the failure cut the grow operations
must preserve these bytes. The theorem does not assume their contents
again at the epilogue, or make a call to the failed allocation.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime.Failure
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1600000
set_option format.width 200

def prologue : List Nat := [
  0xd10483ff,0xa90e6ffc,0xa90f57f6,0xa9104ff4,0xa9117bfd,0x910443fd]

private def stp (i : Nat) :=
  0xa9000000 + (28 + 2*i)*32768 + savedReg (2*i+1)*1024 + 31*32 + savedReg (2*i)

theorem slots : (List.range 8).map savedReg = [28,27,22,21,20,19,29,30] ∧
    prologue = [0xd1000000 + 288*1024 + 31*32 + 31] ++
      (List.range 4).map stp ++ [0x91000000 + 272*1024 + 31*32 + 29] := by decide +kernel

def invokeScratch (slide : Word) :=
  Boundary.Image.caller[20]?.bind fun w => AdapterCall.bl w (slide + Bridge.Edges.pc 20)

theorem target (slide : Word) :
    invokeScratch slide = some (slide + 0x100007258,slide + 0x100000d0c) :=
  Bridge.Edges.calls slide 20 .scratch (by simp [Bridge.Edges.sites])

private def save (x : Regs) (m : Memory) : Nat → Memory
  | 0 => m
  | n+1 => write64 (save x m n) (offset (x 31 - 288) (224+8*n)) (x (savedReg n))

def setupFrame (x : Regs) (m : Memory) := save x m 8

variable {x y : Regs} {m a : Memory} {v : Vectors} {b : Bases} {k : Nat}
  {slide : Word} {f : Primitive} {s : Totals}

private theorem byte (h : Partial y m v b k) (sp : y 31 = x 31 - 288)
    (i j : Nat) (hj : j < 8) (n : Nat) (hi : i < n) (hn : n ≤ 8) :
    save x a n (offset (y 31) (224+8*i+j)) = some (lane (x (savedReg i)) j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [save,← sp,write64,position h (by omega),position h (by omega)]
    by_cases eq : i = n
    · subst n
      rw [if_pos (by omega),← Nat.add_assoc (y 31).toNat (224+8*i) j,Nat.add_sub_cancel_left]
    · rw [if_neg (by omega)]
      exact ih (by omega) (by omega)

def Preserved (x y : Regs) (a m : Memory) :=
  ∀ i, i < 64 → m (offset (y 31) (224+i)) = setupFrame x a (offset (y 31) (224+i))

theorem bank (h : Partial y m v b k) (sp : y 31 = x 31 - 288)
    (same : Preserved x y a m) (i : Nat) (hi : i < 8) :
    read64 m (offset (y 31) (224+8*i)) = some (x (savedReg i)) := by
  apply littleEndian
  intro j hj
  have join : offset (offset (y 31) (224+8*i)) j = offset (y 31) (224+(8*i+j)) := by
    simp [offset,BitVec.ofNat_add,BitVec.add_assoc]
  rw [join,same _ (by omega),← Nat.add_assoc 224]
  exact byte h sp i j hj 8 hi (by decide)

theorem denied (h : Partial y m v b k) (lo hi : Word)
    (free : External f (y 31) ((List.range k).map b)) (aligned : slide.toNat % 4096 = 0)
    (sp : y 31 = x 31 - 288) (lr : x 30 = slide + 0x100000d0c)
    (same : Preserved x y a m)
    (rep : RecordMemory.Represents m (Bridge.record (x 31)) s) :
    ∃ r ps, execute slide f y m lo hi = some (r,ps) ∧ ps = (List.range k).map b ∧
      ps.Nodup ∧ consume (owned v b) ps = some [] ∧
      r.regs 31 = x 31 ∧ r.pc = slide + 0x100000d0c ∧
      (∀ i, i < 8 → r.regs (savedReg i) = x (savedReg i)) ∧
      Bridge.Edges.reserve r.mem (r.regs 31) = some 270 ∧
      read64 r.mem (offset (y 31) 712) = some lo ∧ read64 r.mem (offset (y 31) 720) = some hi ∧
      RecordMemory.Represents r.mem (Bridge.record (r.regs 31)) s := by
  have top : offset (y 31) 288 = x 31 := by rw [sp]; exact BitVec.sub_add_cancel _ _
  have orig : RecordMemory.Represents m (Bridge.record (offset (y 31) 288)) s := by
    rw [top]
    exact rep
  obtain ⟨r,ps,done,ids,once,empty,stack,pc,rest⟩ :=
    failed h lo hi free aligned x (bank h sp same) orig
  exact ⟨r,ps,done,ids,once,empty,stack.trans top,pc.trans lr,rest⟩

#print axioms slots
#print axioms target
#print axioms bank
#print axioms denied
end NiuePay.A64.Deferred.Capture.Projection.Lifetime.Failure
