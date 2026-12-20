import RetailStart

/-! Connect the terminating native replay loop to the packet theorems.
The external seed and schedule equalities concern the unique trajectory
computed from boot. No execution witness or answer bytes are inputs. -/
namespace NiuePay.RetailWalk
open RetailRunner (State walk blocks step boot replay published)
open OperationalRetail (lift configured)
open OperationalMachine (Banks)
open OperationalEffects (machine)
open RetailPublication (program)
open RetailPacket (views)
open SegmentRetail (Bytes point offset)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-- A failed step leaves the state unchanged here. Only successful
prefixes are used in the theorem. -/
def trajectory (raw : ByteArray) (s : State) : Nat → State
  | 0 => s
  | i+1 =>
    let t := trajectory raw s i
    match step raw t i with
    | .ok u => u
    | .error _ => t

variable {img raw h : ByteArray} {s t first : State} {j n p : Nat}

structure Prefix (raw : ByteArray) (first : State) (j : Nat) (s : State) : Prop where
  current : trajectory raw first j = s
  valid : ∀ i, i < j → step raw (trajectory raw first i) i = .ok (trajectory raw first (i+1))

theorem next (start : Prefix raw first j s) (ok : step raw s j = .ok t) :
    Prefix raw first (j+1) t := by
  have eq : trajectory raw first (j+1) = t := by
    simp only [trajectory,start.current,ok]
  refine ⟨eq,?_⟩
  intro i hi
  by_cases h : i = j
  · subst i
    rw [eq,start.current]
    exact ok
  exact start.valid i (by omega)

theorem interval (start : Prefix raw first j s) (ok : walk raw h n j p s = .ok t) :
    Prefix raw first (j+n) t := by
  induction n generalizing j p s with
  | zero =>
    rw [walk] at ok
    cases ok
    exact start
  | succ n ih =>
    rw [walk] at ok
    split at ok <;> try contradiction
    cases hs : step raw s j with
    | error reason => rw [hs] at ok; cases ok
    | ok u =>
      rw [hs] at ok
      rw [show j+(n+1) = j+1+n by omega]
      exact ih (next start hs) (p:=p+4) ok

theorem chain (start : Prefix raw first j s) (ok : blocks raw h n j p s = .ok t) :
    Prefix raw first 20069979 t ∧ t.pos = raw.size := by
  induction n generalizing j p s with
  | zero =>
    rw [blocks] at ok
    split at ok <;> try contradiction
    rename_i done
    split at ok <;> try contradiction
    rename_i last
    cases ok
    simp at done last
    exact ⟨done.1 ▸ start,last⟩
  | succ n ih =>
    rw [blocks] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i u entered
    split at ok <;> try contradiction
    exact ih (interval start entered) ok

theorem accepted (opening : boot img = some first) (ok : replay img raw h = .ok t) :
    Prefix raw first 20069979 t ∧ t.pos = raw.size := by
  unfold replay at ok
  rw [opening] at ok
  exact chain (n:=33) (p:=0) (j:=0) ⟨rfl,by intro i hi; omega⟩ ok

/-- The boot image, seed, checkpoint identities and complete ordered PC
stream are checked separately by the evidence readers. -/
structure Evidence (img raw : ByteArray) (first : State) (fixed : Bytes) : Prop where
  opening : boot img = some first
  input : RetailSeed.Loaded (views (trajectory raw first) 0).mem
  entry : views (trajectory raw first) 0 = point fixed 0
  code : RetailTrace.Loaded RetailTraceData.pages (views (trajectory raw first) 0).mem
  seen : ∀ i, i ≤ 33 → ContinuousRetail.Snapshot (views (trajectory raw first) (offset i)) (point fixed i)
  pcs : (List.range 20069979).map (fun i => (views (trajectory raw first) i).pc.toNat) =
    RetailTrace.stream RetailTraceData.pieces

variable {fixed : Bytes} {x : Banks}

theorem packets (record : Evidence img raw first fixed) (ok : replay img raw h = .ok t) :
    RetailPacket.Run raw (trajectory raw first) fixed := by
  obtain ⟨done,last⟩ := accepted record.opening ok
  exact RetailStart.run (b:=img) ⟨record.opening,record.input,record.entry,record.code,record.seen,
    record.pcs,by rw [done.current,last],done.valid⟩

theorem arrival {states : Nat → State} (run : RetailPacket.Run raw states fixed)
    (initial : configured x) (hi : n ≤ 20069979) :
    SegmentReplay.run (machine program) n (lift (views states) x 0) =
      some (lift (views states) x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [SegmentReplay.runAdd,ih (by omega),Option.bind_some]
    rw [SegmentReplay.run,(RetailPacket.instruction run hi initial).1]
    rfl

theorem publishedByte (record : Evidence img raw first fixed) (ok : replay img raw h = .ok t)
    (initial : configured x) (j : Fin 96) :
    published t j = some (RetailResult.byteAt (BlockedChain.publish
      (RetailResult.result RetailSeed.million).outcome.totals) j.val) := by
  have run := packets record ok
  have eq := RetailPacket.independent run initial j
  unfold RetailColumns.atStep at eq
  rw [arrival run initial (Nat.le_refl 20069979)] at eq
  rw [← (accepted record.opening ok).1.current]
  exact eq

#print axioms next
#print axioms interval
#print axioms chain
#print axioms accepted
#print axioms packets
#print axioms arrival
#print axioms publishedByte
end NiuePay.RetailWalk
