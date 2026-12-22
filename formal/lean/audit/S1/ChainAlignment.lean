import ChainAllocator
import ChainFacts

/-! Connect the decoded allocation and switch to their symbolic
binders. The new option facts depend on this attempt alone. -/
namespace Makoto.S1.Chain
open Projection
open Cross (Vars Facts test someTest lengthEq array less asNum dec rank bounds part required)

variable {b : Cursor} {ρ : Env} {p : Schema.Program} {stmt : Schema.Stmt} {s : Frame} {dst : Nat}

def Cursor.allocEnv (b : Cursor) (ρ : Env) (grant : Bool) : Env :=
  { ρ with
    options := fun i => if i = b.base ∨ i = b.base+1 then
      (if grant then some (ρ.ints 4) else none) else ρ.options i
    ints := fun i => if grant ∧ i = b.base+2 then ρ.ints 4 else ρ.ints i }

theorem Cursor.alloc_facts (byte : Word 8 (ρ.ints 4)) (grant : Bool) :
    let τ := b.allocEnv ρ grant
    Holds τ b.alloc ∧
    (∀ arm, (someTest (b.base+1) arm).eval τ 0 ↔ grant = arm) ∧
    (grant = true → Holds τ b.grant ∧ τ.ints (b.base+2) = ρ.ints 4) := by
  cases grant <;>
    simp [alloc,Cursor.grant,allocEnv,someTest,Cross.unpack,holds_cons,holds_nil,E.eval,word,Word] at *
  all_goals grind

theorem Cursor.heap_ok (plan : binding p stmt = some (allocPlan dst))
    (byte : Word 8 (ρ.ints 4)) (input : s 4 = some (.num .u8 (ρ.ints 4)))
    (empty : s dst = none ∧ s (dst+1) = none) (oracle : Heap.Oracle) (next : Nat) :
    let grant := oracle next
    let τ := b.allocEnv ρ grant
    ∃ t, runAllocator p stmt s grant = some (grant,t) ∧
      runBox (allocPlan dst) dst s oracle next = some ((grant,t),next+1) ∧
      Heap.run oracle next (.boxTryNew (Value.num .u8 (ρ.ints 4))) =
        some (.allocated ((τ.options b.base).map (Value.num .u8)),next+1) ∧
      Holds τ b.alloc ∧
      (∀ arm, (someTest (b.base+1) arm).eval τ 0 ↔ grant = arm) ∧
      (if grant then
        Holds τ b.grant ∧ t = setSlot s (dst+1) (some (.box (.num .u8 (τ.ints (b.base+2)))))
       else t = s) := by
  obtain ⟨t,exec,run⟩ := allocator_ok plan input empty oracle next
  obtain ⟨facts,arms,unpacked⟩ := Cursor.alloc_facts (b := b) byte (oracle next)
  refine ⟨t,exec,run,?_,facts,arms,?_⟩
  · cases h : oracle next <;> simp [Heap.run,h,allocEnv]
  · rw [run_allocator_of plan] at exec
    obtain ⟨yes,no⟩ := allocate_ok input empty
    cases h : oracle next
    · rw [h,no] at exec
      exact (Prod.mk.inj (Option.some.inj exec)).2.symm
    · rw [h,yes] at exec
      obtain ⟨proof,payload⟩ := unpacked h
      rw [h] at proof payload
      refine ⟨proof,?_⟩
      rw [payload]
      exact (Prod.mk.inj (Option.some.inj exec)).2.symm

end Makoto.S1.Chain
