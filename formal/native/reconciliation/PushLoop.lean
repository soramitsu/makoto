import PushBatch
import PushSnapshot

/-!
Read the first updated length from memory and reconstruct the rows
from the indexed stores. Feed only this snapshot to the linked batch.
Buffers are private across the callee. Its effects on the opening ledger
are modeled by Linked.call. The fuel and input position are mathematical
counters, as in the separately checked scalar control flow.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Pusher
open NiuePay.Batch ColumnMemory
open DeltaStream (shape Report)
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option format.width 200
attribute [local irreducible] pump reset Retail.generate Refill.endSeed Linked.call recoverRows

def visit (p q : Word) (b : Bases) (noise : Nat → Clobber) :
    Nat → Nat → Totals → Nat → Stage → Option Report
  | _, 0, s, k, _ => some ⟨s,k,0⟩
  | 0, _+1, _, _, _ => none
  | fuel+1, n+1, s, k, t => do
    let span := min 65535 (n+1)
    let u ← pump p q noise span (reset p t)
    let len ← read64 u.mem.head (offset p 16)
    let rows ← recoverRows u.mem.data b len.toNat 0
    let out ← Linked.call (shape len.toNat) s rows
    let next := k + out.accepted.toNat
    if out.code = 0 then visit p q b noise fuel (n+1-span) out.totals next u
    else some ⟨out.totals,next,out.code⟩

private theorem pieces (n : Nat) (x : Word) :
    let k := min 65535 n
    let rows := (Retail.generate n x).map project
    let front := (Retail.generate k x).map project
    rows.take 65535 = front ∧ front.length = k ∧
      rows.drop 65535 = (Retail.generate (n-k) (Refill.endSeed k x)).map project := by
  let k := min 65535 n
  have le : k ≤ n := Nat.min_le_right _ _
  have eq := (Refill.splitAt k (n-k) x).1
  rw [Nat.add_sub_of_le le] at eq
  have bound : ((Retail.generate n x).map project).length = n := by
    rw [List.length_map,Retail.count]
  have cut : ∀ f : Nat → List Row → List Row, f = List.take ∨ f = List.drop →
      f 65535 ((Retail.generate n x).map project) = f k ((Retail.generate n x).map project) := by
    intro f key
    by_cases small : 65535 ≤ n
    · rw [show k = 65535 from Nat.min_eq_left small]
    · have h : k = n := Nat.min_eq_right (by omega)
      rcases key with rfl|rfl
      · rw [List.take_of_length_le (by omega),List.take_of_length_le (by omega)]
      · rw [List.drop_eq_nil_of_le (by omega),List.drop_eq_nil_of_le (by omega)]
  have len : ((Retail.generate k x).map project).length = k := by rw [List.length_map,Retail.count]
  refine ⟨?_,len,?_⟩
  · rw [cut List.take (.inl rfl),eq,List.map_append]
    simpa only [len] using (List.take_left (l₁ := (Retail.generate k x).map project)
      (l₂ := (Retail.generate (n-k) (Refill.endSeed k x)).map project))
  · rw [cut List.drop (.inr rfl),eq,List.map_append]
    simpa only [len] using (List.drop_left (l₁ := (Retail.generate k x).map project)
      (l₂ := (Retail.generate (n-k) (Refill.endSeed k x)).map project))

private theorem oneRound (fuel n : Nat) (s : Totals) (k : Nat) (x : Word) :
    let span := min 65535 (n+1)
    let rows := (Retail.generate span x).map project
    loop 65535 (fuel+1) s k ((Retail.generate (n+1) x).map project) =
      (Linked.call (shape span) s rows).bind (fun out =>
      let next := k + out.accepted.toNat
      if out.code = 0 then
        loop 65535 fuel out.totals next
          ((Retail.generate (n+1-span) (Refill.endSeed span x)).map project)
      else some ⟨out.totals,next,out.code⟩) := by
  obtain ⟨front,len,rest⟩ := pieces (n+1) x
  have nonempty : ((Retail.generate (n+1) x).map project).length = n+1 := by
    rw [List.length_map,Retail.count]
  generalize (Retail.generate (n+1) x).map project = rows at nonempty front rest ⊢
  cases rows with
  | nil => simp at nonempty
  | cons r rs =>
    rw [loop,front,len,rest]
    rfl

variable {t : Stage} {p q : Word} {v : Vectors} {b : Bases}

theorem agrees (h : Ready t.mem p v b) (inv : Refill.Live t.regs)
    (fit : q.toNat + 160 < 2^64) (noise : Nat → Clobber) (fuel n : Nat)
    (fits : ∀ c, c < 8 → min 65535 n ≤ (v c).cap) (s : Totals) (k : Nat) :
    visit p q b noise fuel n s k t =
      loop 65535 fuel s k ((Retail.generate n (t.regs.x 21)).map project) := by
  induction fuel generalizing t v n s k with
  | zero =>
    cases n with
    | zero => rw [Retail.generate]; rfl
    | succ n => rw [Retail.generate,List.map_cons]; rfl
  | succ fuel ih =>
    cases n with
    | zero => rw [Retail.generate]; rfl
    | succ n =>
      let span := min 65535 (n+1)
      obtain ⟨u,out,ran,reuse,ready,kept,seed⟩ := block h inv fit noise span fits
      obtain ⟨header,rows⟩ := snapshot ready reuse h.2.2
        (by rw [Retail.count]; exact fits)
        (by rw [Retail.count]; exact Nat.min_le_left _ _)
      rw [Retail.count] at header rows
      have small : span ≤ 65535 := Nat.min_le_left _ _
      have val : (BitVec.ofNat 64 span).toNat = span := by
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      have room (c : Nat) (hc : c < 8) : min 65535 (n+1-span) ≤ (out c).cap := by
        rw [reuse.capacity c hc]
        have := fits c hc
        omega
      have more (s' : Totals) (k' : Nat) := ih ready kept (n+1-span) room s' k'
      dsimp only [span] at ran header val rows more seed
      rw [visit,oneRound]
      simp only [ran,Option.bind_eq_bind,Option.bind_some,header,val,rows,more,seed]

#print axioms agrees
end NiuePay.A64.Deferred.Capture.Projection.Pusher
