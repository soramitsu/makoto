import SeedImage
import SeedLoop
import CaptureInitialized

/-!
Start just after successful allocation. The live input to the call
at the column setup is the x22 allocation and x8 length that survived
the entire loop. The receipt memory comes from the instruction path.
No typed rows, fill function or assumed validity enter the execution.
-/
namespace NiuePay.A64.Deferred.Capture.Generator
open NiuePay.Batch ColumnMemory ClosureFrame
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
attribute [local irreducible] walk run Retail.generate Retail.receipt finalSeed
  start Encoding.write advance Image.accepts

def build (code data : List Nat) (p : Word) (s : State) (m : Memory) :
    Option (State × Memory) :=
  if Image.accepts code data then walk 1000000 (start p s) m else none

theorem rejects {code data : List Nat} (different : code ≠ Image.words ∨ data ≠ Image.constants)
    (p : Word) (s : State) (m : Memory) : build code data p s m = none := by
  have bad : ¬Image.accepts code data = true := by
    intro h
    obtain ⟨hc, hd⟩ := (Image.exactness code data).mp h
    exact different.elim (fun ne => ne hc) (fun ne => ne hd)
  exact if_neg bad

theorem finished (p : Word) (room : p.toNat + 160000000 < 2^64) (s : State) (m : Memory) :
    ∃ t fill, build Image.words Image.constants p s m =
        some (t, Encoding.write m p (Retail.generate 1000000 Retail.seed) fill) ∧
      t.x 2 = 0 ∧ t.x 8 = 1000000 ∧ t.x 22 = p ∧
      t.x 10 = offset p 160000000 + 122 ∧
      t.x 3 = finalSeed 1000000 Retail.seed := by
  obtain ⟨entry, initial⟩ := prepared p s
  obtain ⟨t,fill,done,ready,seed⟩ :=
    generated 999999 entry room m
  rw [initial] at done seed
  rw [build, if_pos Image.matched]
  exact ⟨t,fill,done,ready.count,ready.length,ready.original,ready.cursor,seed⟩

def execute (code data : List Nat) (a : Initialized.Arena) (s : State) (old : Memory)
    (x : Regs) (slide : Word) (noise : Physical.Send.Noise) : Option Physical.Verdict.Exit := do
  let (t, m) ← build code data a.p s old
  if t.x 2 = 0 ∧ t.x 8 = 1000000 then run m (t.x 22) a.s a.b x slide noise
  else none

/-- The receipt bytes checked at exit are the exact result of the
generation pass, including all inactive payloads and the old padding. -/
theorem linked (a : Initialized.Arena) (s : State) (old : Memory)
    (x : Regs) (slide : Word) (noise : Physical.Send.Noise) :
    ∃ t m ret totals, build Image.words Image.constants a.p s old = some (t,m) ∧
      execute Image.words Image.constants a s old x slide noise = some (.ok ret) ∧
      readTuple ret.mem (destination a.s) = some totals ∧
      Sums Plan.blank totals (fun w => (((Retail.generate 1000000 Retail.seed).map project).map w).sum) ∧
      ret.sp = a.s ∧ ret.target = slide + Code.linked.resume ∧
      ∀ q, (receipts a.p).contains q → ret.mem q = m q := by
  obtain ⟨t,fill,done,zero,len,ptr,_⟩ := finished a.p a.room s old
  obtain ⟨ret, totals, ok, tuple, sums, sp, pc, safe⟩ :=
    Initialized.seeded ⟨a,old,fill,x,slide,noise⟩ Retail.seed
  refine ⟨t,_,ret,totals,done,?_,tuple,sums,sp,pc,safe⟩
  rw [execute,done]
  simp only [Option.bind_eq_bind, Option.bind_some, zero, len, ptr, and_self, if_true]
  exact ok

#print axioms rejects
#print axioms finished
#print axioms linked
end NiuePay.A64.Deferred.Capture.Generator
