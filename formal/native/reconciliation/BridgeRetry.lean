import BridgeResult

/-!
At the pre-destruction cut the buffers still exist. Regenerate the
uncommitted suffix from its own seed and reuse those buffers, starting
at the exact returned memory. An unchanged refusal commits no rows.
This models retry at that cut, not unwinding a timed assertion.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Bridge
open NiuePay.Batch ColumnMemory
open DeltaStream (Report)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option format.width 200
attribute [local irreducible] Retail.generate Refill.endSeed stream restart execute

theorem suffix (seed : Word) {n k : Nat} (bound : k ≤ n) :
    ((Retail.generate n seed).map project).drop k =
      (Retail.generate (n-k) (Refill.endSeed k seed)).map project := by
  have split := (Refill.splitAt k (n-k) seed).1
  rw [Nat.add_sub_of_le bound] at split
  have tail := List.drop_left (l₁ := (Retail.generate k seed).map project)
    (l₂ := (Retail.generate (n-k) (Refill.endSeed k seed)).map project)
  rw [List.length_map,Retail.count] at tail
  rw [split,List.map_append,tail]

variable {sp seed : Word} {v : Vectors} {b : Bases} {s : Totals}
  {n : Nat} {m post : Memory} {o : Report}

theorem again (h : State sp v b post o.totals) (size : n < 2^64)
    (room : ∀ c, c < 8 → min 65535 n ≤ (v c).cap)
    (ok : stream 65535 s ((Retail.generate n seed).map project) = some o)
    (bad : o.code ≠ 0) (e : Environment) (g : Generator.State) (slot : Refill.Slot) :
    ∃ z w, restart sp e g slot (Refill.endSeed o.accepted seed) (n-o.accepted) post =
      some (⟨o.totals,0,o.code⟩,z) ∧ State sp w b z o.totals ∧ Keep sp post z ∧
      ∀ c, c < 8 → (w c).cap = (v c).cap := by
  have length : ((Retail.generate n seed).map project).length < 2^64 := by
    rw [List.length_map,Retail.count]
    exact size
  have bound := (summary length ok).bound
  rw [List.length_map,Retail.count] at bound
  have repeatCall := retry length ok bad (other := 65535) (by decide) (by decide)
  rw [suffix seed bound] at repeatCall
  have space (c : Nat) (hc : c < 8) : min 65535 (n-o.accepted) ≤ (v c).cap := by
    have := room c hc
    omega
  exact lift h e g slot _ _ space repeatCall

theorem refused (h : Reserved sp v b m) (ledger : RecordMemory.Represents m (record sp) s)
    (e : Environment) (g : Generator.State) (slot : Refill.Slot) (size : n < 2^64)
    (room : ∀ c, c < 8 → min 65535 n ≤ (v c).cap)
    (done : execute sp e g slot seed n m = some (o,post)) (bad : o.code ≠ 0)
    (noise : Boundary.Noise) (e' : Environment) (g' : Generator.State) (slot' : Refill.Slot) :
    ∃ z w, restart sp e' g' slot' (Refill.endSeed o.accepted seed) (n-o.accepted) post =
      some (⟨o.totals,0,o.code⟩,z) ∧ State sp w b z o.totals ∧ Keep sp m z ∧
      ∀ c, c < 8 → (w c).cap = (v c).cap := by
  obtain ⟨r,y,u,ran,state,held,capacity,ok,_⟩ :=
    joined h ledger e noise g slot seed n size room
  have same := Option.some.inj (ran.symm.trans done)
  cases same
  have space (c : Nat) (hc : c < 8) : min 65535 n ≤ (u c).cap := by
    rw [capacity c hc]
    exact room c hc
  obtain ⟨z,w,next,good,kept,cap⟩ := again state size space ok bad e' g' slot'
  exact ⟨z,w,next,good,held.trans kept,fun c hc => (cap c hc).trans (capacity c hc)⟩

#print axioms suffix
#print axioms again
#print axioms refused
end NiuePay.A64.Deferred.Capture.Projection.Bridge
