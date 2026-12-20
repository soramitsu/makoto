import RetailBackend
import RetailPublication

/-! Refinement of the flat array backend to the instruction model.
The concrete implementation can fail if memory is unmapped, if an
address overflows or if a transfer's claimed input byte is wrong. -/
namespace NiuePay.RetailRefinement
open SegmentReplay (Addr View)
open OperationalStep (applyEvents access MemoryEvent)
open RetailBytes RetailDecode
set_option autoImplicit false
set_option maxHeartbeats 4000000

def image (m : Image) : SegmentRetail.Bytes :=
  fun a => (readByte m a.toNat).map UInt8.toBitVec

def event (e : Request) : MemoryEvent :=
  ⟨e.writing,BitVec.ofNat 64 e.address,e.value.toBitVec⟩

theorem projection (d : Option Transfer) :
    (requests d).map event = RetailISA.events d := by
  cases d with
  | none => rfl
  | some t =>
    simp only [requests,List.map_map,RetailISA.events]
    rfl

theorem single {m n : Image} {e : Request} (ok : transact m e = some n) :
    access (image m) (event e) = some (image n) := by
  unfold transact at ok
  split at ok <;> try contradiction
  rename_i bound
  have addr : (event e).address.toNat = e.address := Nat.mod_eq_of_lt bound
  have same (p : Addr) : p = (event e).address ↔ p.toNat = e.address := by
    rw [← addr]
    exact ⟨fun h => congrArg BitVec.toNat h, BitVec.eq_of_toNat_eq⟩
  split at ok
  · rename_i store
    obtain ⟨found,_,after⟩ := stores ok
    obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp found
    have old : image m (event e).address = some u.toBitVec := by simp [image,addr,hu]
    have writing : (event e).writing = true := store
    simp only [access,old,writing,↓reduceIte,Option.pure_def]
    apply congrArg some
    funext p
    simp only [image,after,same]
    split <;> rfl
  · rename_i read
    split at ok <;> try contradiction
    rename_i found
    cases ok
    have old : image m (event e).address = some (event e).value := by
      simp only [image,addr,found]
      rfl
    have no : (event e).writing ≠ true := read
    simp [access,old,no]

theorem ordered {m n : Image} {es : List Request}
    (ok : es.foldlM transact m = some n) :
    applyEvents (image m) (es.map event) = some (image n) := by
  induction es generalizing m with
  | nil =>
    have eq : m = n := Option.some.inj ok
    rw [eq]
    rfl
  | cons e es ih =>
    rw [List.map_cons,OperationalStep.next]
    change (transact m e).bind (fun q => es.foldlM transact q) = some n at ok
    cases step : transact m e with
    | none => rw [step] at ok; cases ok
    | some q =>
      rw [step,Option.bind_some] at ok
      rw [single step,Option.bind_some]
      exact ih ok

theorem memory {m n : Image} {d : Option Transfer} (ok : perform m d = some n) :
    applyEvents (image m) (RetailISA.events d) = some (image n) := by
  rw [← projection]
  exact ordered ok

open RetailBackend
open OperationalGuard (accepts Pinned probes)

/-- The bank is total on the 65 logical registers. No out-of-range
natural numbers may survive truncation by the architectural view. -/
def Valid (s : State) : Prop :=
  s.pc < 2^64 ∧ s.regs.size = 65 ∧ ∀ i, i < 65 → values s.regs i < 2^width i

def view (s : State) : View :=
  { pc := BitVec.ofNat 64 s.pc
    x := fun i => BitVec.ofNat 64 (values s.regs i.val)
    sp := BitVec.ofNat 64 (values s.regs 31)
    nzcv := BitVec.ofNat 4 (values s.regs 32)
    q := fun i => BitVec.ofNat 128 (values s.regs (33+i.val))
    mem := image s.regions }

variable {s : State} {w idx : Nat} {e : Effect} {m : Image}

theorem slots (valid : Valid s) : RetailISA.registers (view s) = values s.regs := by
  obtain ⟨_,size,range⟩ := valid
  funext i
  unfold RetailISA.registers
  split
  · rename_i h
    exact Nat.mod_eq_of_lt (by simpa [width,show i < 32 by omega] using range i (by omega))
  split
  · subst i
    exact Nat.mod_eq_of_lt (range 31 (by decide))
  split
  · subst i
    exact Nat.mod_eq_of_lt (range 32 (by decide))
  split
  · rename_i h
    have eq : 33+(i-33) = i := by omega
    dsimp only [view]
    rw [eq]
    exact Nat.mod_eq_of_lt (by simpa [width,show ¬i < 32 by omega,show i ≠ 32 by omega] using range i (by omega))
  · simp [values,Array.getElem?_eq_none (by omega : s.regs.size ≤ i)]

theorem fetch (s : State) : HiddenSupport.fetch (view s) = word s := by
  simp only [word,HiddenSupport.fetch,view,image]
  simp [Option.bind_map,Function.comp_def]

theorem loadEq (s : State) : RetailISA.memory (view s) = load s.regions := by
  funext i
  simp [RetailISA.memory,view,image,load,Option.map_map,Function.comp_def]

theorem decoded (valid : Valid s) (ok : decode s w = some e) :
    execute (RetailISA.registers (view s)) (RetailISA.memory (view s))
      (view s).pc.toNat w = some e := by
  rw [slots valid,loadEq,show (view s).pc.toNat = s.pc from Nat.mod_eq_of_lt valid.1]
  exact ok

theorem updatedAt (valid : Valid s) (i : Nat) (hi : i < 65) :
    values (commit s e m).regs i = updated e.writes (values s.regs) i := by
  change ((RetailDelta.applyBank s.regs e.writes)[i]?).getD 0 = _
  rw [RetailDelta.register _ _ _ (by rw [valid.2.1]; exact hi)]
  rfl

theorem rendered (valid : Valid s) :
    RetailISA.render (view s) e (image m) = view (commit s e m) := by
  unfold RetailISA.render
  rw [slots valid]
  simp only [view]
  congr 1
  · exact congrArg (BitVec.ofNat 64) (updatedAt (e:=e) (m:=m) valid 31 (by decide)).symm
  · exact congrArg (BitVec.ofNat 4) (updatedAt (e:=e) (m:=m) valid 32 (by decide)).symm
  · funext i
    exact congrArg (BitVec.ofNat 64) (updatedAt (e:=e) (m:=m) valid i.val (by omega)).symm
  · funext i
    exact congrArg (BitVec.ofNat 128) (updatedAt (e:=e) (m:=m) valid (33+i.val) (by omega)).symm

theorem validCommit (valid : Valid s) (pc : e.next < 2^64)
    (bounds : e.writes.all bounded = true) : Valid (commit s e m) := by
  refine ⟨pc,by simp [commit,valid.2.1],?_⟩
  intro i hi
  rw [updatedAt valid i hi]
  have lemma (ws : List (Nat × Nat)) (ok : ws.all bounded = true) :
      updated ws (values s.regs) i < 2^width i := by
    induction ws with
    | nil => exact valid.2.2 i hi
    | cons p tail ih =>
      obtain ⟨j,x⟩ := p
      simp only [List.all_cons,Bool.and_eq_true,bounded,decide_eq_true_eq] at ok
      by_cases eq : i = j
      · subst j
        simpa [updated,List.lookup] using ok.1.2
      · have no : (i == j) = false := by simpa using eq
        simpa [updated,List.lookup,no] using ih ok.2
  exact lemma e.writes bounds

theorem permit (valid : Valid s) (pass : permitted s idx e = true) :
    accepts (view s).pc (RetailISA.events e.data) = true ∧
    ∀ a b, MemoryEvent.mk true a b ∈ RetailISA.events e.data → RetailMonitor.permitted idx a := by
  simp only [permitted,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
  have safeAt (r : Request) (h : r ∈ requests e.data) := of_decide_eq_true (pass.2 r h)
  rw [← projection]
  constructor
  · simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      show (view s).pc.toNat = s.pc from Nat.mod_eq_of_lt valid.1]
    refine ⟨pass.1,?_⟩
    intro b hb
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp hb
    have hr := safeAt r h
    have eq : (event r).address.toNat = r.address := Nat.mod_eq_of_lt (by omega)
    simp only [OperationalGuard.allowed,eq,decide_eq_true_eq]
    change _ ∧ _ ∧ (r.writing = true → _)
    exact ⟨hr.1,hr.2.1,fun hw => by have := hr.2.2 hw; omega⟩
  · intro a b hb
    obtain ⟨r,h,eq⟩ := List.mem_map.mp hb
    have hr := safeAt r h
    have addr := congrArg MemoryEvent.address eq
    have wr := congrArg MemoryEvent.writing eq
    have dst : a.toNat = r.address := by
      change _ = a at addr
      rw [← addr]
      exact Nat.mod_eq_of_lt (by omega)
    unfold RetailMonitor.permitted
    rw [dst]
    exact hr.2.2 wr

/-- A successful invocation of the actual array interpreter establishes
the normal transition. No record of the step's destination is an input
to advance. The store permission covers every occurrence in the trace. -/
theorem advanceSound {t : State} (valid : Valid s)
    (ok : advance s idx = some (w,e,t)) :
    Valid t ∧ HiddenSupport.fetch (view s) = some w ∧
    (RetailISA.normal (view s) w).2 = some (view t) ∧
    accepts (view s).pc (RetailISA.normal (view s) w).1 = true ∧
    ∀ a b, MemoryEvent.mk true a b ∈ (RetailISA.normal (view s) w).1 → RetailMonitor.permitted idx a := by
  unfold advance at ok
  cases hw : word s with
  | none => simp [hw] at ok
  | some u =>
    cases hd : decode s u with
    | none => simp [hw,hd] at ok
    | some z =>
      simp only [hw,hd,Option.bind_eq_bind,Option.bind_some] at ok
      split at ok <;> try contradiction
      rename_i allowed
      cases hm : perform s.regions z.data with
      | none => simp [hm] at ok
      | some n =>
        rw [hm] at ok
        cases ok
        have eq : (view s).mem = image s.regions := rfl
        have safe := permit valid allowed.2.2
        refine ⟨validCommit valid allowed.1 allowed.2.1,(fetch s).trans hw,?_⟩
        simp only [RetailISA.normal,decoded valid hd,eq,memory hm,Option.map_some,
          rendered valid,true_and]
        exact safe

/-- The schedule and checkpoints stay separate from the executable
interpreter. They are the same premises used in the seed audit. -/
structure Run (states : Nat → State) (fixed : SegmentRetail.Bytes) : Prop where
  start : Valid (states 0)
  input : RetailSeed.Loaded (view (states 0)).mem
  entry : view (states 0) = SegmentRetail.point fixed 0
  code : RetailTrace.Loaded RetailTraceData.pages (view (states 0)).mem
  seen : ∀ i, i ≤ 33 → ContinuousRetail.Snapshot (view (states (SegmentRetail.offset i)))
    (SegmentRetail.point fixed i)
  pcs : (List.range 20069979).map (fun i => (view (states i)).pc.toNat) =
    RetailTrace.stream RetailTraceData.pieces
  next : ∀ i, i < 20069979 → ∃ w e, advance (states i) i = some (w,e,states (i+1))

variable {states : Nat → State} {fixed : SegmentRetail.Bytes}
theorem recorded (run : Run states fixed) :
    OperationalRetail.Recorded RetailISA.normal (fun i => view (states i)) fixed := by
  have valid (i : Nat) (hi : i ≤ 20069979) : Valid (states i) := by
    induction i with
    | zero => exact run.start
    | succ j ih =>
      obtain ⟨_,_,step⟩ := run.next j hi
      exact (advanceSound (ih (by omega)) step).1
  refine ⟨run.input,run.entry,run.code,run.seen,run.pcs,?_⟩
  intro i hi
  obtain ⟨w,_,step⟩ := run.next i hi
  obtain ⟨_,fetchOK,stepOK,_,writes⟩ := advanceSound (valid i (by omega)) step
  exact ⟨w,fetchOK,stepOK,writes⟩

theorem publication {x y : OperationalMachine.Banks} (run : Run states fixed)
    (loaded : OperationalGuard.Mapped (view (states 0)).mem)
    (initial : OperationalRetail.configured x)
    (change : HiddenState.VaryOnly HiddenRegisters.excluded x.cells y.cells) (j : Fin 96) :
    (RetailColumns.atStep (OperationalEffects.machine RetailPublication.program)
      ⟨view (states 0),y⟩ 20069979).view.mem (BitVec.ofNat 64 (0x330000fa0+j.val)) =
    some (RetailResult.byteAt (BlockedChain.publish
      (RetailResult.result RetailSeed.million).outcome.totals) j.val) :=
  RetailPublication.publication (recorded run) loaded initial change j

end NiuePay.RetailRefinement

#print axioms NiuePay.RetailRefinement.projection
#print axioms NiuePay.RetailRefinement.single
#print axioms NiuePay.RetailRefinement.ordered
#print axioms NiuePay.RetailRefinement.memory
#print axioms NiuePay.RetailRefinement.slots
#print axioms NiuePay.RetailRefinement.fetch
#print axioms NiuePay.RetailRefinement.loadEq
#print axioms NiuePay.RetailRefinement.decoded
#print axioms NiuePay.RetailRefinement.updatedAt
#print axioms NiuePay.RetailRefinement.rendered
#print axioms NiuePay.RetailRefinement.validCommit
#print axioms NiuePay.RetailRefinement.permit
#print axioms NiuePay.RetailRefinement.advanceSound
#print axioms NiuePay.RetailRefinement.recorded
#print axioms NiuePay.RetailRefinement.publication
