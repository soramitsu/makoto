import OperationalGuard
import RetailISA

/-! Concrete specialization to the executable retail subset. The effect
relation uses the fetched word, ordered byte transfers, register updates,
and precisely those pinned controls and descriptor bytes that are checked.
It contains no step, faithful-decoder, trace-shape or dependency premise.
Publication additionally requires the visible execution observations.
Validation of those observations against an external run is separate. -/
namespace NiuePay.RetailPublication
open SegmentReplay (View Addr)
open SegmentRetail (Bytes)
open RetailDecode (Effect)
open RetailISA (registers memory events render normal consistent)
open OperationalStep (applyEvents)
open OperationalMachine OperationalEffects
open OperationalRetail (Recorded lift configured)
open OperationalGuard (guarded accepts Pinned probes reads Mapped Probe)
open RetailColumns (atStep)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def program : Program := guarded normal

def Commit (s t : CPU) (word : Nat) (e : Effect) (m : Bytes) : Prop :=
  HiddenSupport.fetch s.view = some word ∧
  RetailDecode.execute (registers s.view) (memory s.view) s.view.pc.toNat word = some e ∧
  accepts s.view.pc (events e.data) = true ∧
  Pinned s.banks (probes s.view.pc (events e.data)) ∧
  applyEvents s.view.mem (events e.data) = some m ∧
  render s.view e m = t.view ∧ t.banks = s.banks

variable {s t : CPU} {w : Nat} {e : Effect} {m : Bytes}

/-- Successful decode and transport suffice for the proposed visible
result. Neither the end memory nor the registers come from a checkpoint. -/
theorem proposal (h : Commit s t w e m) :
    (normal s.view w).1 = events e.data ∧ (normal s.view w).2 = some t.view := by
  obtain ⟨_,executed,_,_,bytes,reg,_⟩ := h
  simp only [normal,executed,bytes,Option.map_some,reg,and_self]

theorem trace (h : Commit s t w e m) :
    cycle program s =
      (.read (.control 27) 0 :: (reads (probes s.view.pc (events e.data)) ++
        (events e.data).map Event.memory),some t) := by
  obtain ⟨log,ok⟩ := proposal h
  obtain ⟨fetch,_,allowed,pinned,_,_,same⟩ := h
  rw [← log] at allowed pinned
  rw [program,OperationalGuard.accepted consistent pinned fetch ok allowed,log,← same]

theorem step (s t : CPU) : (machine program).step s = some t ↔
    ∃ word effect bytes, Commit s t word effect bytes := by
  constructor
  · intro done
    obtain ⟨word,fetch,pass,pinned,ok,same⟩ :=
      (OperationalGuard.successor consistent s t).mp done
    obtain ⟨effect,bytes,executed,log,access,reg⟩ := RetailISA.commit ok
    rw [log] at pass pinned
    exact ⟨word,effect,bytes,fetch,executed,pass,pinned,access,reg,same⟩
  · rintro ⟨word,effect,bytes,h⟩
    exact congrArg Prod.snd (trace h)

/-- The hidden projection retains *every* bank including private
storage. Equality of successful decoder outputs recovers the whole CPU. -/
theorem injective : Function.Injective project := by
  rintro ⟨v,⟨r,c,p,h⟩⟩ ⟨u,⟨q,d,a,g⟩⟩ same
  simp only [project,Prod.mk.injEq] at same
  obtain ⟨vu,eq⟩ := same
  have rq : r = q := funext fun i => congrFun eq (.reg i)
  have cd : c = d := funext fun i => congrFun eq (.control i)
  have pa : p = a := funext fun i => congrFun eq (.physical i)
  have hg : h = g := funext fun i => BitVec.eq_of_toNat_eq (congrFun eq (.privateCell i))
  rw [vu,rq,cd,pa,hg]

theorem decoded (s t : CPU) :
    (HiddenState.eval (decode program s.view) s.banks.cells).2 = some (project t) ↔
    ∃ word effect bytes, Commit s t word effect bytes := by
  rw [← step,exactStep,observe]
  change ((machine program).step s).map project = some (project t) ↔ _
  rw [Option.map_eq_some_iff]
  exact ⟨fun ⟨_,done,eq⟩ => (injective eq) ▸ done,fun h => ⟨_,h,rfl⟩⟩

theorem failed (s : CPU) :
    (HiddenState.eval (decode program s.view) s.banks.cells).2 = none ↔
    ∀ t word effect bytes, ¬Commit s t word effect bytes := by
  rw [← fault]
  constructor
  · intro err t word effect bytes h
    have done := (step s t).mpr ⟨word,effect,bytes,h⟩
    rw [err] at done
    cases done
  · intro no
    cases done : (machine program).step s with
    | none => rfl
    | some t =>
      obtain ⟨word,effect,bytes,h⟩ := (step s t).mp done
      exact False.elim (no _ _ _ _ h)

/-- Only the eight checked physical bytes are needed for a descriptor.
Other rows of the live table need not equal the boot table. -/
theorem word {pc a : Addr} {log : List OperationalStep.MemoryEvent}
    (pin : Pinned s.banks (probes pc log))
    (all : ∀ j, Probe.entry (OperationalGuard.offset a j) ∈ probes pc log)
    (lo : 2^32 ≤ a.toNat) (hi : a.toNat < 2^34) :
    let k := RetailMonitor.index a.toNat lo hi
    RetailMonitor.word (OperationalRetail.table s) k = RetailMonitor.word RetailMonitor.boot k := by
  dsimp only [RetailMonitor.word]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  have arg := pin _ (all j)
  change OperationalRetail.table s (OperationalGuard.offset a j) =
    RetailMonitor.boot (OperationalGuard.offset a j) at arg
  have row : OperationalGuard.offset a j =
      (⟨8*(RetailMonitor.index a.toNat lo hi).val+j.val,by omega⟩ : RetailMonitor.TableByte) :=
    Fin.ext (OperationalGuard.row lo hi j).1
  rw [row] at arg
  rw [arg]

theorem fetch (h : Commit s t w e m) (j : Fin 4) :
    let a := s.view.pc.toNat + j.val
    let table := OperationalRetail.table s
    ∃ lo hi, RetailMonitor.translate table a lo hi = a ∧
      RetailMonitor.writable (RetailMonitor.word table (RetailMonitor.index a lo hi)) = false ∧
      RetailMonitor.executable (RetailMonitor.word table (RetailMonitor.index a lo hi)) = true := by
  obtain ⟨_,_,pass,pinned,_⟩ := h
  rw [accepts,Bool.and_eq_true,decide_eq_true_eq] at pass
  have lo : 2^32 ≤ s.view.pc.toNat + j.val := by omega
  have hi : s.view.pc.toNat + j.val < 2^34 := by omega
  have entry := word (s := s) pinned (OperationalGuard.coverage _ _).2.1
    pass.1.1 (by omega)
  have row : RetailMonitor.index (s.view.pc.toNat + j.val) lo hi =
      RetailMonitor.index s.view.pc.toNat pass.1.1 (by omega) := by
    apply Fin.ext
    simp only [RetailMonitor.index]
    omega
  rw [← row] at entry
  obtain ⟨same,wr,ex⟩ := RetailMonitor.mapping _ lo hi
  refine ⟨lo,hi,?_⟩
  unfold RetailMonitor.translate
  rw [entry]
  exact ⟨same,wr.trans (decide_eq_false (by omega)),ex.trans (decide_eq_true (by omega))⟩

theorem data {d : OperationalStep.MemoryEvent} (h : Commit s t w e m)
    (hit : d ∈ events e.data) :
    let a := d.address.toNat
    let table := OperationalRetail.table s
    ∃ lo hi, RetailMonitor.translate table a lo hi = a ∧
      (d.writing = true →
        let entry := RetailMonitor.word table (RetailMonitor.index a lo hi)
        RetailMonitor.writable entry = true ∧ RetailMonitor.executable entry = false) := by
  obtain ⟨_,_,pass,pinned,_⟩ := h
  rw [accepts,Bool.and_eq_true] at pass
  obtain ⟨lo,hi,identity,write⟩ :=
    OperationalGuard.permission (List.all_eq_true.mp pass.2 _ hit)
  have entry := word (s := s) pinned ((OperationalGuard.coverage _ _).2.2 d hit) lo hi
  refine ⟨lo,hi,?_,?_⟩
  · unfold RetailMonitor.translate
    rw [entry]
    exact identity
  · intro dir
    rw [entry]
    exact write dir

/-- A sufficient entry-domain check using just the thirteen monitored
architectural regions. The table lives in the physical bank. -/
theorem mapped (inside : ∀ a b, m a = some b → ∃ r : Fin 13,
    (RetailMonitor.area r).1 ≤ a.toNat ∧
    a.toNat < (RetailMonitor.area r).1 + (RetailMonitor.area r).2) : Mapped m := by
  intro a b h
  obtain ⟨r,left,right⟩ := inside a b h
  have span := RetailMonitor.geometry.2.2.2.1 r
  omega

variable {v : Nat → View} {fixed : Bytes} {x y : Banks}

theorem execution (ref : Recorded normal v fixed) (loaded : Mapped (v 0).mem)
    (initial : configured x) {i : Nat} (hi : i < 20069979) :
    ∃ word effect bytes, Commit (lift v x i) (lift v x (i+1)) word effect bytes :=
  (step _ _).mp ((OperationalGuard.reference consistent ref loaded initial).next i hi)

theorem publication (ref : Recorded normal v fixed) (loaded : Mapped (v 0).mem)
    (initial : configured x) (change : HiddenState.VaryOnly HiddenRegisters.excluded x.cells y.cells)
    (j : Fin 96) :
    (atStep (machine program) (lift v y 0) 20069979).view.mem
      (BitVec.ofNat 64 (0x330000fa0+j.val)) =
    some (RetailResult.byteAt (BlockedChain.publish
      (RetailResult.result RetailSeed.million).outcome.totals) j.val) :=
  OperationalGuard.publication consistent ref loaded initial change j

theorem independent (ref : Recorded normal v fixed) (loaded : Mapped (v 0).mem)
    (initial : configured x) (j : Fin 96) :
    (atStep (machine program) (lift v x 0) 20069979).view.mem
      (BitVec.ofNat 64 (0x330000fa0+j.val)) =
    some (RetailResult.byteAt (BlockedChain.publish
      (RetailResult.result RetailSeed.million).outcome.totals) j.val) :=
  OperationalGuard.independent consistent ref loaded initial j

#print axioms proposal
#print axioms trace
#print axioms step
#print axioms injective
#print axioms decoded
#print axioms failed
#print axioms word
#print axioms fetch
#print axioms data
#print axioms mapped
#print axioms execution
#print axioms publication
#print axioms independent
end NiuePay.RetailPublication
