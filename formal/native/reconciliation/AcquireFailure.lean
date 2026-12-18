import AcquireLoop

/-!
The first null result stops the scan. Nothing is required of later
allocator results, since they are never requested.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Acquire
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1800000
set_option format.width 200

def reason (n k : Nat) : Error := (k,alignedWord k,request n k)

variable {x : Regs} {slide : Word} {b : Bases} {a m : Memory} {effect : Effects}
  {n k : Nat}

theorem failed (r : Room x) (pres : Preserves x effect) (pos : 0 < n)
    (bound : n ≤ 65535) (hk : k < 8) (zero : b k = 0)
    (live : Grid m (cells x) n k b) (slide : Word) :
    ∃ z, advance x slide b effect n k (some (m,none)) = some (z,some (reason n k)) ∧
      Grid z (cells x) n k b ∧ Frame x m z := by
  obtain ⟨g,f⟩ := retained r live pres hk (1,alignedWord k,request n k)
  have run := evaluated r live pos bound hk slide effect
  dsimp only at run
  simp only [if_pos zero] at run
  refine ⟨_,?_,g,f⟩
  rw [advance]
  simp only [Option.bind_eq_bind,Option.bind_some,run]
  rfl

theorem stopped {e : Error} (done : loop x slide a b effect n k = some (m,some e))
    (j : Nat) (le : k ≤ j) : loop x slide a b effect n j = some (m,some e) := by
  induction j with
  | zero => have eq : k = 0 := by omega
            exact eq ▸ done
  | succ j ih =>
    by_cases e : k = j+1
    · exact e ▸ done
    · rw [loop,ih (by omega)]; rfl

theorem Contract.prior (h : Contract x n k b) (i : Nat) (hi : i < k) : b i ≠ 0 := by
  have ok := h.nonnull i
  rw [pointers,if_pos hi] at ok
  exact ok

theorem failureState (r : Room x) (pres : Preserves x effect)
    (pos : 0 < requested x) (hk : k < 8) (h : Contract x (requested x) k b)
    (zero : b k = 0) (slide : Word) (a : Memory) :
    ∃ m, scratch x slide a b effect = some (m,some (reason (requested x) k)) ∧
      Grid m (cells x) (requested x) k b ∧ Frame x (base x slide a) m := by
  obtain ⟨z,first,live,frame⟩ := successPrefix r pres pos (limit x) h.count h.prior slide a
  obtain ⟨v,next,g,f⟩ := failed r pres pos (limit x) hk zero live slide
  have done : loop x slide a b effect (requested x) (k+1) =
      some (v,some (reason (requested x) k)) := by rw [loop,first,next]
  rw [scratch,if_neg (fun eq => (Nat.ne_of_gt pos) ((splitAt x).mp eq))]
  exact ⟨v,stopped done 8 (by omega),g,frame.then f⟩

theorem partialState (r : Room x) (pos : 0 < requested x) (hk : k < 8)
    (h : Contract x (requested x) k b) (g : Grid m (cells x) (requested x) k b)
    (slide : Word) :
    Lifetime.Failure.Partial (localRegs x slide) m (vectors (requested x) k b m)
      (pointers b k) k := by
  have size := r.localFit
  have above := r.top.2.1
  refine ⟨?_,?_,(linked x slide).2.2.2.2,h.space m,g.live r.header.2.1 r.header.2.2 m,hk,?_⟩
  · change 32 ≤ (home x).toNat
    omega
  · change (home x).toNat + 768 ≤ 2^64
    omega
  · intro i _
    change (if i < k then requested x else 0) ≠ 0 ↔ i < k
    split <;> omega

#print axioms failed
#print axioms stopped
#print axioms Contract.prior
#print axioms failureState
#print axioms partialState
end NiuePay.A64.Deferred.Capture.Projection.Acquire
