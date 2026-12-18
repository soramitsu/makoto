import AcquireFailure
import AcquireOpening

/-!
Join both outcomes to the actual scratch epilogue. On failure, pass
the two words read from the grow result through destruction into the
bounded caller. On success, transfer ownership and skip destruction.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Acquire
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1800000
set_option format.width 200

open Lifetime (External Primitive)
open Lifetime.Failure (reload savedReg leave)

-- Both branches start at the actual return from the reservation scan.
def finish (x : Regs) (slide : Word) (f : Primitive) (d : Delivery) :
    Option (Bridge.Exit.Return × List Word) := do
  match d.2 with
  | some (_,lo,hi) => Lifetime.Failure.execute slide f (localRegs x slide) d.1 lo hi
  | none =>
    let z ← runCopy ((Image.scratchWords.drop 174).take 18) d.1 (home x) (resultSlot x)
    let ret ← leave (localRegs x slide) z
    return (ret,[])

def reserve (x : Regs) (slide : Word) (a : Memory) (b : Bases)
    (effect : Effects) (f : Primitive) :=
  (scratch x slide a b effect).bind (finish x slide f)

variable {x : Regs} {slide : Word} {b : Bases} {a m : Memory} {effect : Effects}
  {f : Primitive} {k : Nat}

theorem addresses (b : Bases) (k : Nat) :
    (List.range k).map (pointers b k) = (List.range k).map b := by
  apply List.map_congr_left
  intro i hi
  exact if_pos (List.mem_range.mp hi)

attribute [local irreducible] Lifetime.Failure.execute

theorem denied (x : Regs) (slide : Word) (f : Primitive) (m : Memory) (k : Nat) (lo hi : Word) :
    finish x slide f (m,some (k,lo,hi)) = Lifetime.Failure.execute slide f (localRegs x slide) m lo hi :=
  rfl

theorem refused (r : Room x) (pres : Preserves x effect)
    (pos : 0 < requested x) (hk : k < 8) (h : Contract x (requested x) k b)
    (zero : b k = 0) (aligned : slide.toNat % 4096 = 0)
    (free : External f (home x) ((List.range k).map b)) (a : Memory) :
    ∃ z, reserve x slide a b effect f = some (z,(List.range k).map b) ∧
      ((List.range k).map b).Nodup ∧ z.regs 31 = Bridge.Init.sp x ∧
      z.pc = slide + 0x100000d0c ∧
      reload z = some (-1,alignedWord k,request (requested x) k) ∧
      Bridge.Edges.reserve z.mem (z.regs 31) = some 270 ∧
      RecordMemory.Represents z.mem (Bridge.record (z.regs 31)) Plan.blank := by
  obtain ⟨m,performed,live,frame⟩ := failureState r pres pos hk h zero slide a
  have size := r.space
  have l := Bridge.Init.layout x (by omega) r.aligned (h.away m size)
  have ledger := Bridge.Init.kept l (fun _ => frame.ledger r)
  have cut := partialState r pos hk h live slide
  have external : External f (localRegs x slide 31) ((List.range k).map (pointers b k)) := by
    rw [addresses]; exact free
  obtain ⟨z,ps,returned,ids,once,_,sp,pc,got,edge,record⟩ :=
    Lifetime.Failure.observed cut (alignedWord k) (request (requested x) k) external aligned
      (linked x slide).2.2.2.1 (linked x slide).2.1 (linked x slide).2.2.1 (frame.saves r) ledger
  rw [addresses] at ids
  subst ps
  refine ⟨z,?_,once,sp,pc,got,edge,record⟩
  rw [reserve,performed,Option.bind_some,reason,denied]
  exact returned

theorem accepted (r : Room x) (frame : Frame x (base x slide a) m)
    (live : Grid m (cells x) (requested x) k b)
    (all : complete x k) (h : Contract x (requested x) k b)
    (performed : scratch x slide a b effect = some (m,none)) (f : Primitive) :
    ∃ z, reserve x slide a b effect f = some (z,[]) ∧
      z.regs 31 = Bridge.Init.sp x ∧ z.pc = slide + 0x100000d0c ∧
      (∀ i, i < 8 → z.regs (savedReg i) = incoming x slide (savedReg i)) ∧
      Bridge.Opening x a z.mem (vectors (requested x) k b z.mem) (pointers b k) := by
  have fit := r.localFit
  obtain ⟨z,back,sp,pc,regs,mem⟩ := restored (by change (home x).toNat + 288 ≤ _; omega)
    (linked x slide).2.2.2.1 (frame.endSaves r)
  refine ⟨z,?_,sp,pc,regs,?_⟩
  · rw [reserve,performed,Option.bind_some]
    change (do
      let v ← runCopy ((Image.scratchWords.drop 174).take 18) m (home x) (resultSlot x)
      let ret ← leave (localRegs x slide) v
      return (ret,[])) = _
    rw [run]
    simp only [Option.bind_eq_bind,Option.bind_some,back]
    rfl
  · rw [mem]
    exact opening r frame live all h

#print axioms addresses
#print axioms denied
#print axioms refused
#print axioms accepted
end NiuePay.A64.Deferred.Capture.Projection.Acquire
