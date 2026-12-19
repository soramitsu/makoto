import RetailDraw
import RetailPrefixes

/-! Connect the retail input stream and the 17 accumulator snapshots to
the row semantics. The cursor is threaded through the variable-length
draws. The certificate only checks arithmetic, and the loaded bytes must
separately be identified with the generated rows. -/
namespace NiuePay.RetailSeed
open RetailDraw (Receipt State bits transition sample credit step walk seed initial)
open RetailResult (aggregate scheduledRow)
open BlockedColumns (rowAt Memory stored field stride)
open RetailColumns (Input address bases)
open Batch (Row)
open BlockedTotals (Totals)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem right {x : Nat} {w : BitVec 64} (eq : x = w.toNat) (i : Nat) :
    x ^^^ (x >>> i) = (w ^^^ (w >>> i)).toNat := by
  rw [BitVec.toNat_xor, BitVec.toNat_ushiftRight, eq]

private theorem left {x : Nat} {w : BitVec 64} (eq : x = w.toNat) (i : Nat) :
    x ^^^ ((x <<< i) % 18446744073709551616) = (w ^^^ (w <<< i)).toNat := by
  rw [BitVec.toNat_xor, BitVec.toNat_shiftLeft, eq]

private theorem product {x : Nat} {w : BitVec 64} (eq : x = w.toNat) :
    bits x = (w * 0x2545f4914f6cdd1d).toNat := by
  rw [BitVec.toNat_mul, eq]
  rfl

theorem exactWord (word : BitVec 64) :
    RetailDraw.next word.toNat = (transition word).toNat ∧
    bits (RetailDraw.next word.toNat) = (transition word * 0x2545f4914f6cdd1d).toNat := by
  have first := right (rfl : word.toNat = word.toNat) 12
  have second := left first 25
  have third := right second 27
  exact ⟨third,product third⟩

theorem bounded {x : Nat} (hx : x < 2^64) :
    RetailDraw.next x < 2^64 ∧ bits (RetailDraw.next x) < 2^64 := by
  have eq : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx]
  obtain ⟨state,draw⟩ := exactWord (BitVec.ofNat 64 x)
  rw [eq] at state draw
  constructor
  · rw [state]; exact BitVec.isLt _
  · rw [draw]; exact BitVec.isLt _

def Good : Receipt → Prop
  | .maintenance due paid => 0 < due ∧ due ≤ 1000 ∧ paid ≤ due
  | .payment n paid => 1 ≤ n ∧ n ≤ 3 ∧ paid ≤ 30

private theorem positive (k : Nat) : 0 < RetailDraw.fee k ∧ RetailDraw.fee k ≤ 1000 := by
  unfold RetailDraw.fee
  split <;> try decide
  split <;> try decide
  split <;> try decide
  split <;> decide

private def choose (a b c d z u : Nat) : Nat × Receipt :=
  if a % 5 = 0 then
    let due := RetailDraw.fee (b % 5)
    if c % 10 = 0 then (u,.maintenance due (d % due))
    else (z,.maintenance due due)
  else
    let count := b % 3 + 1
    (z,.payment count (if c % 3 = 0 then 0 else count*10))

private theorem choice (a b c d z u : Nat) :
    Good (choose a b c d z u).2 ∧ (choose a b c d z u).1 ∈ [z,u] := by
  unfold choose
  dsimp only
  split
  · have fee := positive (b % 5)
    split
    · exact ⟨⟨fee.1, fee.2, Nat.le_of_lt (Nat.mod_lt _ fee.1)⟩,by simp⟩
    · exact ⟨⟨fee.1, fee.2, Nat.le_refl _⟩,by simp⟩
  · refine ⟨?_,by simp⟩
    simp only [Good]
    split <;> omega

private theorem casesOf (x : Nat) :
    Good (sample x).2 ∧ (sample x).1 ∈ [RetailDraw.next (RetailDraw.next (RetailDraw.next x)),
      RetailDraw.next (RetailDraw.next (RetailDraw.next (RetailDraw.next x)))] := by
  let a := RetailDraw.next x
  let b := RetailDraw.next a
  let c := RetailDraw.next b
  let d := RetailDraw.next c
  exact choice (bits a) (bits b) (bits c) (bits d) c d

theorem generated (x : Nat) : Good (sample x).2 := (casesOf x).1

theorem cursor {x : Nat} (small : x < 2^64) : (sample x).1 < 2^64 := by
  have c := (bounded (bounded (bounded small).1).1).1
  have selected := (casesOf x).2
  rw [List.mem_cons,List.mem_singleton] at selected
  rcases selected with third | fourth
  · rw [third]
    exact c
  · rw [fourth]
    exact (bounded c).1

def row : Receipt → Row
  | .maintenance due paid =>
    ⟨0,BitVec.ofNat 64 due,BitVec.ofNat 64 paid,BitVec.ofNat 64 (due-paid),0,0,0,4⟩
  | .payment n paid =>
    ⟨1,BitVec.ofNat 64 paid,BitVec.ofNat 64 paid,0,BitVec.ofNat 64 n,
      BitVec.ofNat 64 n,BitVec.ofNat 64 paid,11⟩

theorem scheduled {r : Receipt} (ok : Good r) : scheduledRow (row r) := by
  cases r with
  | maintenance due paid =>
    obtain ⟨_,bound,le⟩ := ok
    refine ⟨?_,?_,.inl ⟨rfl,rfl,rfl⟩⟩ <;> simp only [row,BitVec.toNat_ofNat] <;> omega
  | payment n paid =>
    obtain ⟨pos,bound,small⟩ := ok
    refine ⟨rfl,?_,.inr ⟨rfl,rfl,?_,?_,rfl,rfl,rfl⟩⟩ <;> simp only [row,BitVec.toNat_ofNat] <;> omega

def rows : Nat → Nat → List Row
  | 0, _ => []
  | n+1, x => row (sample x).2 :: rows n (sample x).1

theorem length (n x : Nat) : (rows n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [rows,List.length_cons,ih]

theorem valid (n x : Nat) : ∀ r ∈ rows n x, r.valid := by
  induction n generalizing x with
  | zero => simp [rows]
  | succ n ih =>
    intro r hr
    rw [rows,List.mem_cons] at hr
    rcases hr with rfl | tail
    · exact RetailResult.valid (scheduled (generated x))
    · exact ih _ _ tail

theorem take (n k x : Nat) : (rows n x).take k = rows (min n k) x := by
  induction n generalizing k x with
  | zero => simp [rows]
  | succ n ih =>
    cases k with
    | zero => simp [rows]
    | succ k =>
      rw [show min (n+1) (k+1) = min n k + 1 by omega, rows, rows, List.take_succ_cons, ih]
def output (s : State) : Totals :=
  ⟨s.maintenance,s.scheduled,s.received,s.forgiven,s.payments,s.qualifying,s.credited⟩

def merge (x y : Totals) : Totals :=
  ⟨x.maintenance+y.maintenance,x.scheduled+y.scheduled,x.received+y.received,
   x.forgiven+y.forgiven,x.payments+y.payments,x.qualifying+y.qualifying,x.credited+y.credited⟩

private theorem small {x : Nat} (h : x ≤ 1000) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem added (s : State) (z : Nat) {r : Receipt} (ok : Good r) (xs : List Row) :
    merge (output (credit s z r)) (aggregate xs) =
    merge (output s) (aggregate (row r :: xs)) := by
  cases r with
  | maintenance due paid =>
    obtain ⟨_,bound,le⟩ := ok
    simp [credit,output,merge,aggregate,row,Nat.add_assoc,
      small bound,small (show paid ≤ 1000 by omega),small (show due-paid ≤ 1000 by omega)]
  | payment n paid =>
    obtain ⟨_,bound,le⟩ := ok
    simp [credit,output,merge,aggregate,row,Nat.add_assoc,
      small (show paid ≤ 1000 by omega),small (show n ≤ 1000 by omega)]

private theorem creditCursor (s : State) (x : Nat) (r : Receipt) : (credit s x r).cursor = x := by
  cases r <;> rfl

private theorem advanced (s : State) : (step s).cursor = (sample s.cursor).1 :=
  creditCursor s (sample s.cursor).1 (sample s.cursor).2

theorem walkBounds (n : Nat) {s : State} (small : s.cursor < 2^64) :
    (walk n s).cursor < 2^64 := by
  induction n generalizing s with
  | zero => exact small
  | succ n ih =>
    rw [RetailDraw.advance]
    exact ih (by rw [advanced]; exact cursor small)

theorem totals (n : Nat) (s : State) :
    output (walk n s) = merge (output s) (aggregate (rows n s.cursor)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [RetailDraw.advance,ih,advanced,rows]
    exact added s _ (generated _) _

def million := rows 1000000 seed
def extent (k : Nat) := min 1000000 (k*65535)

theorem atPrefix (k : Nat) :
    aggregate (million.take (k*65535)) = output (walk (extent k) initial) := by
  rw [million,take,totals]
  simp only [initial,merge,output,Nat.zero_add,extent]

private theorem atZero (r : Row) (xs : List Row) : rowAt (r::xs) 0 = r := rfl

private theorem atLater (r : Row) (xs : List Row) (j : Nat) :
    rowAt (r::xs) (j+1) = rowAt xs j := rfl

private theorem walkZero (s : State) : walk 0 s = s := rfl

/-- The row at an arbitrary index uses the cursor left by all earlier
receipts, including their optional fourth draws. -/
theorem position (s : State) {j n : Nat} (hj : j < n) :
    rowAt (rows n s.cursor) j = row (sample (walk j s).cursor).2 := by
  induction j generalizing s n with
  | zero =>
    cases n with
    | zero => omega
    | succ => rw [rows,atZero,walkZero]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [rows,atLater,RetailDraw.advance]
      have later := ih (step s) (n := n) (by omega)
      rw [advanced] at later
      exact later

def receiptAt (j : Nat) : Row := row (sample (walk j initial).cursor).2

theorem ordered {j : Nat} (hj : j < 1000000) : rowAt million j = receiptAt j :=
  position initial hj

/-- Only the original pointer, header and column bytes need to be
identified with the generator. No list, validity test or sum is supplied. -/
structure Loaded (mem : Memory) : Prop where
  capture : stored mem 0x320000000 0x320002000
  header : ∀ c, c < 8 →
    stored mem (0x320002000+24*c) 1000000 ∧
    stored mem (0x320002000+24*c+8) (bases c) ∧
    stored mem (0x320002000+24*c+16) 1000000
  columns : ∀ c, c < 8 → ∀ j, j < 1000000 → ∀ i, i < stride c →
    mem (BitVec.ofNat 64 (address c j i)) = some (field (receiptAt j) c i)

theorem loaded {mem : Memory} : Loaded mem ↔ Input mem million := by
  constructor
  · intro h
    refine ⟨length _ _,h.capture,h.header,?_⟩
    intro c hc j hj i hi
    rw [ordered hj]
    exact h.columns c hc j hj i hi
  · intro h
    refine ⟨h.capture,h.header,?_⟩
    intro c hc j hj i hi
    rw [← ordered hj]
    exact h.columns c hc j hj i hi

/-- At the first waived maintenance receipt reject a skipped row, changed seed,
changed cursor, and even a one-unit discrepancy in a single total. -/
theorem controls :
    let expected : State := ⟨5597491758182410618,7,2400,2366,34,42,82,620⟩
    RetailDraw.equal (walk 49 initial) expected = true ∧
    RetailDraw.equal (walk 48 initial) expected = false ∧
    RetailDraw.equal (walk 49 {initial with cursor := seed+1}) expected = false ∧
    RetailDraw.equal (walk 49 initial) {expected with cursor := expected.cursor+1} = false ∧
    RetailDraw.equal (walk 49 initial) {expected with forgiven := expected.forgiven+1} = false := by
  decide +kernel

#print axioms exactWord
#print axioms bounded
#print axioms generated
#print axioms cursor
#print axioms scheduled
#print axioms length
#print axioms valid
#print axioms take
#print axioms walkBounds
#print axioms totals
#print axioms atPrefix
#print axioms position
#print axioms ordered
#print axioms loaded
#print axioms controls
end NiuePay.RetailSeed
