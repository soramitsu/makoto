import SailPath
import RetailEnd

/-! Substitute the projected branch handlers in the guarded machine.
The other opcodes still use RetailISA. Reuse the verified schedule and
the initial read-only image to establish dispatch membership at each
step. There is no assumption about branch outcomes or later fetches. -/
namespace NiuePay.SailReplay
open SegmentReplay (View)
open OperationalMachine (CPU Banks join)
open OperationalEffects (Program machine cycle afterFetch executeMany)
open OperationalRetail (lift configured)
open RetailISA (registers memory events render)
open RetailPacket (views)
open RetailPublication (program)
open SailControl (fromC isBranch effect)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def normal : OperationalStep.Normal := fun v w =>
  if isBranch w then
    match (fromC v.pc.toNat w).bind (effect (registers v) v.pc.toNat) with
    | none => ([],none)
    | some e =>
      let log := events e.data
      (log,(OperationalStep.applyEvents v.mem log).map (render v e))
  else RetailISA.normal v w

def mixed : Program := OperationalGuard.guarded normal

theorem body {v : View} {w : Nat} (site : (v.pc.toNat,w) ∈ HiddenRegisters.sites) :
    normal v w = RetailISA.normal v w := by
  unfold normal
  split
  · rename_i branch
    rw [RetailISA.normal,(SailSites.branch site branch (registers v) (memory v)).2]
    cases (fromC v.pc.toNat w).bind (effect (registers v) v.pc.toNat) <;> rfl
  · rfl

/-- The branch replacement preserves the event order as well as the
entire successor or trap, even with an unconfigured bank at this site. -/
theorem one {s : CPU} (site : HiddenSupport.selected s.view) :
    cycle mixed s = cycle program s := by
  obtain ⟨w,fetch,member⟩ := site
  have same : mixed s.view w = program s.view w := by
    simp only [mixed,program,OperationalGuard.guarded,body member]
  simp only [cycle,afterFetch,fetch,same]

variable {raw img h : ByteArray} {states : Nat → RetailRunner.State}
variable {first t : RetailRunner.State} {fixed : SegmentRetail.Bytes} {x : Banks}

theorem fetched (run : RetailPacket.Run raw states fixed) (init : configured x)
    {i : Nat} (hi : i < 20069979) : HiddenSupport.selected (views states i) :=
  RetailExecution.visits (OperationalRetail.evidence (RetailPacket.reference run init))
    i hi _ (RetailWalk.arrival run init (Nat.le_of_lt hi))

private theorem recount (xs ys : List Nat) (f : Nat → Nat) (p q : Nat → Bool)
    (k : Nat) (pcs : xs.map f = ys) (counted : ys.countP q = k)
    (agree : ∀ i ∈ xs, p i = q (f i)) : xs.countP p = k := by
  rw [← pcs,List.countP_map] at counted
  exact (List.countP_congr (fun i h => by rw [agree i h,Function.comp_apply])).trans counted

/-- Count the actual fetched branch words, not just the addresses
appearing in the reference file. -/
theorem branches (run : RetailPacket.Run raw states fixed) :
    (List.range 20069979).countP (fun i =>
      (HiddenSupport.fetch (views states i)).any isBranch) = 183729 := by
  refine recount _ _ (fun i => (views states i).pc.toNat) _ SailCensus.marked _ run.pcs
    SailCensus.visits ?_
  intro i hit
  obtain ⟨w,fetch,site⟩ := fetched run RetailEnd.profile (List.mem_range.mp hit)
  have eq : SailCensus.marked (views states i).pc.toNat = isBranch w :=
    by have e := List.all_eq_true.mp SailCensus.inventory ((views states i).pc.toNat,w) site
       exact eq_of_beq e
  simp only [fetch,Option.any_some,eq]

theorem path (run : RetailPacket.Run raw states fixed) :
    SailPath.run ((List.range 20069979).map (fun i => (views states i).pc.toNat))
      SailPath.entry = some SailPath.done := by
  rw [run.pcs]
  exact SailPath.path

theorem interval (run : RetailPacket.Run raw states fixed) (init : configured x)
    (n i : Nat) (limit : i+n ≤ 20069979) :
    executeMany mixed n (lift (views states) x i) =
      executeMany program n (lift (views states) x i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hi : i < 20069979 := by omega
    have eq := one (s := lift (views states) x i) (fetched run init hi)
    have next : (cycle program (lift (views states) x i)).2 =
        some (lift (views states) x (i+1)) := (RetailPacket.instruction run hi init).1
    simp only [executeMany,eq,join,next,ih (i+1) (by omega)]

theorem trace (ref : RetailEnd.Record img h first fixed) (ok : RetailRunner.replay img raw h = .ok t)
    (init : configured x) :
    executeMany mixed 20069979 ⟨RetailRefinement.view first.toState,x⟩ =
    executeMany program 20069979 ⟨RetailRefinement.view first.toState,x⟩ :=
  interval (RetailWalk.packets (RetailEnd.evidence ref ok) ok) init 20069979 0 (by decide)

theorem arrival (ref : RetailEnd.Record img h first fixed) (ok : RetailRunner.replay img raw h = .ok t)
    (init : configured x) :
    SegmentReplay.run (machine mixed) 20069979 ⟨RetailRefinement.view first.toState,x⟩ =
      some ⟨RetailRefinement.view t.toState,x⟩ := by
  rw [← (OperationalEffects.steps _ _ _).1,trace ref ok init,(OperationalEffects.steps _ _ _).1]
  exact RetailEnd.arrival ref ok init

/-- Bind each published byte to the final state of the mixed machine. -/
theorem result (ref : RetailEnd.Record img h first fixed) (ok : RetailRunner.replay img raw h = .ok t)
    (init : configured x) (j : Fin 96) :
    (RetailColumns.atStep (machine mixed) ⟨RetailRefinement.view first.toState,x⟩ 20069979).view.mem
      (BitVec.ofNat 64 (0x330000fa0+j.val)) =
    some (RetailResult.byteAt (BlockedChain.publish
      (RetailResult.result RetailSeed.million).outcome.totals) j.val) := by
  unfold RetailColumns.atStep
  rw [arrival ref ok init]
  have run := RetailWalk.packets (RetailEnd.evidence ref ok) ok
  have out := RetailPacket.independent run init j
  unfold RetailColumns.atStep at out
  rw [RetailWalk.arrival run init (Nat.le_refl 20069979)] at out
  rw [← (RetailWalk.accepted ref.start.opening ok).1.current]
  exact out

#print axioms body
#print axioms one
#print axioms fetched
#print axioms branches
#print axioms path
#print axioms interval
#print axioms trace
#print axioms arrival
#print axioms result
end NiuePay.SailReplay
