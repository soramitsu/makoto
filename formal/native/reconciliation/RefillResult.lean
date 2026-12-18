import RefillStream

/-!
The read trace of the caller determines how far the producer runs.
A refusal consumes the rest of the current batch at the producer only.
The returned report counts the committed prefix. The seed below is
internal state at the generator cut, not a function return register.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Refill
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
set_option format.width 200
attribute [local irreducible] Retail.generate endSeed Generator.totals observe
  Boundary.evaluate record

variable {p : Word} {v : Vectors} {b : Bases}

theorem through (fit : p.toNat + 160 < 2^64) (calls : Calls) (s : Generator.State)
    (old : Slot) (seed : Word) {k n : Nat} (enough : k ≤ n) :
    observe Code.initWords Code.bodyWords Code.constants calls p s old k seed =
      some (endSeed k seed,((Retail.generate n seed).take k).map project) := by
  have part := (splitAt k (n-k) seed).1
  rw [Nat.add_sub_of_le enough] at part
  have take : (Retail.generate n seed).take k = Retail.generate k seed := by
    rw [part]
    simpa only [Retail.count] using
      (List.take_left (l₁ := Retail.generate k seed)
        (l₂ := Retail.generate (n-k) (endSeed k seed)))
  rw [take,generated fit]

theorem joined (fit : p.toNat + 160 < 2^64) (calls : Calls) (s : Generator.State)
    (old : Slot) (seed : Word) {n : Nat} (size : n < 2^64)
    (noise : Boundary.Noise) (space : Allocated v b)
    (room : roomFor 65535 (Retail.generate n seed) v) (opening : Totals) (m : Memory) :
    let rs := Retail.generate n seed
    ∃ o, let k := readEnd 65535 n o
         Boundary.evaluate Boundary.Image.caller noise opening (rs.map project) =
            some (o,List.range k) ∧
         observe Code.initWords Code.bodyWords Code.constants calls p s old k seed =
            some (endSeed k seed,(rs.take k).map project) ∧
         record 65535 b opening rs v m = some o ∧ Summary opening (rs.map project) o ∧
         (o.code = 0 → k = n) ∧
         (o.code ≠ 0 → o.accepted < k ∧ k - o.accepted ≤ 65535 ∧ Boundary.timed n o = none) := by
  have length : (Retail.generate n seed).length < 2^64 := by rw [Retail.count]; exact size
  obtain ⟨o,ran,actual,post,_,refused⟩ := Boundary.joined noise length space room opening m
  have stream := actual
  rw [implemented (by decide) (by decide) space room] at stream
  have bound := readBound (by decide) (by rw [List.length_map]; exact length) stream
  rw [List.length_map,Retail.count] at bound
  rw [Retail.count] at ran refused
  refine ⟨o,ran,through fit calls s old seed bound.1,actual,post,?_,?_⟩
  · intro ok
    simp only [readEnd,if_pos ok]
  · intro bad
    have h := bound.2.2
    rw [if_neg bad] at h
    exact ⟨h.1,h.2,(refused bad).1⟩

theorem retail (fit : p.toNat + 160 < 2^64) (calls : Calls) (s : Generator.State)
    (old : Slot) (i : Generator.Inputs) (noise : Boundary.Noise) (space : Allocated v b)
    (caps : ∀ c, c < 8 → 65535 ≤ (v c).cap) (m : Memory) :
    let rows := (Retail.generate 1000000 Retail.seed).map project
    ∃ t, Generator.totals i = some t ∧
      observe Code.initWords Code.bodyWords Code.constants calls p s old 1000000 Retail.seed =
        some (endSeed 1000000 Retail.seed,rows) ∧
      Boundary.evaluate Boundary.Image.caller noise Plan.blank rows =
        some (⟨t,1000000,0⟩,List.range 1000000) ∧
      Boundary.timed 1000000 ⟨t,1000000,0⟩ = some t := by
  obtain ⟨t,totals,ran,check⟩ := Boundary.retail i noise space caps m
  exact ⟨t,totals,generated fit calls s old _ _,ran,check⟩

#print axioms through
#print axioms joined
#print axioms retail
end NiuePay.A64.Deferred.Capture.Projection.Refill
