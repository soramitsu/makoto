import OperationalNormal
import RetailExecution

/-! Discharge the abstract decoder assumptions for the operational
machine. For normal, byte-accurate instructions the remaining execution
evidence is stated on architectural views, with no hidden state sequence,
dependency history, memory-change simulation or alternate execution. -/
namespace NiuePay.OperationalRetail
open SegmentReplay (Addr View)
open SegmentRetail (point offset Bytes)
open OperationalMachine OperationalEffects
open OperationalStep (Normal)
open OperationalNormal (Consistent ofNormal)
open RetailMonitor (baseline boot permitted)
open HiddenState (VaryOnly)
open HiddenRegisters (excluded)
open RetailColumns (atStep)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def controls (s : CPU) : RetailMonitor.State := fun i => s.banks.control i.val
def table (s : CPU) : RetailMonitor.Table :=
  fun i => s.banks.physical (RetailMonitor.address i)

def touched (events : List Event) (a : Addr) : Prop :=
  (∃ b, Event.memory ⟨true,a,b⟩ ∈ events) ∨ (∃ n, Event.write (.physical a) n ∈ events)

def writes (p : Program) (states : Nat → CPU) (i : Nat) (a : Addr) : Prop :=
  touched (cycle p (states i)).1 a

variable {p : Program} {states : Nat → CPU} {fixed : Bytes}

theorem physical {s t : CPU} (reached : (machine p).step s = some t) (a : Addr)
    (diff : s.banks.physical a ≠ t.banks.physical a) :
    ∃ n, Event.write (.physical a) n ∈ (cycle p s).1 := by
  apply Classical.byContradiction
  intro no
  have preserve : HiddenState.Preserved (fun k => k = .physical a)
      (HiddenState.actions (machine p) (decoder p) s) := by
    intro k args hit eq
    subst k
    rw [actions] at hit
    obtain ⟨e,mem,h⟩ := List.mem_filterMap.mp hit
    cases e with
    | read | branch | memory => cases h
    | write root n =>
      cases root <;> cases h
      exact no ⟨_,mem⟩
    | heap _ _ _ d _ => cases d <;> cases h
  have last := (faithful p s).symm
  rw [reached,Option.map_some] at last
  exact diff (HiddenState.frame preserve last (.physical a) rfl).symm

/-- Only one path is supplied. All physical and visible memory changes
are covered by the operational events. -/
structure Reference (p : Program) (states : Nat → CPU) (fixed : Bytes) : Prop where
  setup : table (states 0) = boot
  config : RetailMonitor.Matches (fun j => controls (states j))
  next : ∀ i, i < 20069979 → (machine p).step (states i) = some (states (i+1))
  mask : ∀ i, i < 20069979 → ∀ a, writes p states i a → permitted i a
  input : RetailSeed.Loaded (states 0).view.mem
  entry : (states 0).view = point fixed 0
  seen : ContinuousRetail.Observed (machine p) states fixed
  code : RetailTrace.Loaded RetailTraceData.pages (states 0).view.mem
  pcs : RetailTrace.Recorded (machine p) states RetailTraceData.pieces

theorem record (ref : Reference p states fixed) :
    RetailMonitor.Record (machine p) (states 0) states controls table (writes p states) := by
  have bound (j : Nat) (hj : j < offset 33) : j < 20069979 :=
    Nat.lt_of_lt_of_eq hj ContinuousRetail.offsets.2.2.1
  refine ⟨rfl,ref.setup,fun i hi => ref.next i (bound i hi),ref.config,?_,?_,
    fun i hi => ref.mask i (bound i hi)⟩
  · intro i hi a changed
    exact .inl (OperationalStorage.changed (ref.next i (bound i hi)) changed)
  · intro i hi k changed
    exact .inr (physical (ref.next i (bound i hi)) _ (Ne.symm changed))

theorem evidence (ref : Reference p states fixed) :
    RetailExecution.Evidence (machine p) (states 0) states controls table
      (writes p states) fixed :=
  ⟨record ref,fun _ eq _ => congrFun eq 27,ref.input,ref.entry,ref.seen,ref.code,ref.pcs⟩

theorem transfer {a : CPU} (source : Sourced p) (ref : Reference p states fixed)
    (same : (states 0).view = a.view)
    (change : VaryOnly excluded (states 0).banks.cells a.banks.cells) :
    SeededSupport.Result (machine p) (decoder p) (states 0) a fixed excluded ∧
      HiddenState.Visits (machine p) a 20069979 HiddenSupport.selected :=
  RetailExecution.alternate (evidence ref) (faithful p) (direct source _ _) same change

/-- Each pointer access along this script path has a valid, live
allocation and a 64-bit effective address. The allocation extraction is
an external input when the model is used with host-owned storage. -/
theorem mediated (ref : Reference p states fixed) {i w : Nat} (hi : i < 20069979)
    (read : HiddenSupport.fetch (states i).view = some w)
    (v : HeapSafety.Valid (p (states i).view w).regions)
    {owner id a : Nat} {b : BitVec 8} {d : Bool}
    (hit : Event.heap owner id a d b ∈ (cycle p (states i)).1) :
    a < 2^64 ∧ HeapSafety.redeem (p (states i).view w).regions owner id a 1 = some a := by
  have bound : i ≤ offset 33 := by rw [ContinuousRetail.offsets.2.2.1]; omega
  have ok : (states i).banks.control 27 = 0 :=
    congrFun (RetailMonitor.configuration (record ref) bound).1 27
  simp only [cycle,ok,if_true,afterFetch,read,List.mem_cons] at hit
  obtain bad | h := hit
  · cases bad
  have safe := OperationalStorage.safe v h
  exact ⟨safe.1,safe.2.1⟩

variable {body : Normal} {v : Nat → View} {x y : Banks}

def configured (x : Banks) : Prop :=
  (∀ i : RetailMonitor.Field, x.control i.val = baseline i) ∧
  (∀ i : RetailMonitor.TableByte, x.physical (RetailMonitor.address i) = boot i)

def lift (v : Nat → View) (x : Banks) (i : Nat) : CPU := ⟨v i,x⟩

/-- The normal interpreter provides the byte events directly. It need
not assume control preservation, table preservation, trace coverage or
a second successful run. -/
structure Recorded (body : Normal) (v : Nat → View) (fixed : Bytes) : Prop where
  input : RetailSeed.Loaded (v 0).mem
  entry : v 0 = point fixed 0
  code : RetailTrace.Loaded RetailTraceData.pages (v 0).mem
  seen : ∀ i, i ≤ 33 → ContinuousRetail.Snapshot (v (offset i)) (point fixed i)
  pcs : (List.range 20069979).map (fun i => (v i).pc.toNat) =
    RetailTrace.stream RetailTraceData.pieces
  next : ∀ i, i < 20069979 → ∃ w,
    HiddenSupport.fetch (v i) = some w ∧ (body (v i) w).2 = some (v (i+1)) ∧
    ∀ a b, OperationalStep.MemoryEvent.mk true a b ∈ (body (v i) w).1 → permitted i a

theorem counters (v : Nat → View) (initial : configured x) :
    RetailMonitor.Matches (fun j => controls (lift v x j)) := by
  intro r
  have zero : ∀ k : RetailMonitor.Field, RetailBoot.deviations.getD k.val 1 = 0 := by decide
  rw [zero]
  apply (RetailMonitor.counter (by decide)).2.mpr
  exact fun _ _ => initial.1 r

theorem reference (valid : Consistent body) (ref : Recorded body v fixed)
    (initial : configured x) : Reference (ofNormal body) (lift v x) fixed := by
  have mode : x.control 27 = 0 := initial.1 27
  refine ⟨funext initial.2,counters v initial,?_,?_,ref.input,ref.entry,ref.seen,ref.code,ref.pcs⟩
  · intro i hi
    obtain ⟨w,read,success,_⟩ := ref.next i hi
    exact congrArg Prod.snd (OperationalNormal.accepted (s := lift v x i) valid mode read success)
  · intro i hi a writesAt
    obtain ⟨w,read,success,mask⟩ := ref.next i hi
    rw [writes,OperationalNormal.accepted (s := lift v x i) valid mode read success] at writesAt
    simp [touched,lift] at writesAt
    obtain ⟨b,hit⟩ := writesAt
    exact mask a b hit

theorem alternate (valid : Consistent body) (ref : Recorded body v fixed)
    (initial : configured x) (variation : VaryOnly excluded x.cells y.cells) :
    SeededSupport.Result (machine (ofNormal body)) (decoder (ofNormal body))
      (lift v x 0) (lift v y 0) fixed excluded :=
  (transfer (a := lift v y 0) (OperationalNormal.sourced body)
    (reference valid ref initial) rfl variation).1

theorem publication (valid : Consistent body) (ref : Recorded body v fixed)
    (initial : configured x) (variation : VaryOnly excluded x.cells y.cells) (i : Fin 96) :
    (atStep (machine (ofNormal body)) (lift v y 0) 20069979).view.mem
      (BitVec.ofNat 64 (0x330000fa0+i.val)) =
    some (RetailResult.byteAt (BlockedChain.publish
      (RetailResult.result RetailSeed.million).outcome.totals) i.val) :=
  SeededSupport.publication (alternate valid ref initial variation) i

#print axioms physical
#print axioms record
#print axioms evidence
#print axioms transfer
#print axioms mediated
#print axioms counters
#print axioms reference
#print axioms alternate
#print axioms publication
end NiuePay.OperationalRetail
