import OperationalRetail

/-! A fail-closed interpreter for the fixed retail configuration. Before
committing a successful instruction, check the pinned controls and the
identity block descriptors for the fetch and each *data byte* in its
proposal. The preflight is read-only and conservatively repeats descriptor
checks even for adjacent bytes in the same transfer. This is a restriction
of the model, not a reconstruction of an MMU's bus transactions, caches
or fault priority. Data events and register results come from Normal. -/
namespace NiuePay.OperationalGuard
open SegmentReplay (Addr View)
open SegmentRetail (Bytes)
open OperationalStep (Normal MemoryEvent access applyEvents)
open OperationalMachine OperationalEffects
open OperationalNormal (Consistent check complete)
open OperationalRetail (configured lift Recorded Reference writes touched)
open RetailMonitor (Field TableByte baseline boot address index permitted)
open HiddenState (VaryOnly)
open HiddenRegisters (excluded)
open RetailColumns (atStep)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- This addresses the initialized architectural image only. The
translation table lives in a separate physical bank. -/
def Mapped (m : Bytes) : Prop :=
  ∀ a b, m a = some b → 2^32 ≤ a.toNat ∧ a.toNat < 2^34

def allowed (e : MemoryEvent) : Bool :=
  decide (2^32 ≤ e.address.toNat ∧ e.address.toNat < 2^34 ∧
    (e.writing = true → 5*2^30 ≤ e.address.toNat))

def accepts (pc : Addr) (log : List MemoryEvent) : Bool :=
  decide (2^32 ≤ pc.toNat ∧ pc.toNat + 4 ≤ 5*2^30 ∧ pc.toNat % 4 = 0) &&
    log.all allowed

variable {m t : Bytes} {e : MemoryEvent} {i : Nat} {log : List MemoryEvent}

theorem byte (mapped : Mapped m) (ok : access m e = some t) :
    Mapped t ∧ 2^32 ≤ e.address.toNat ∧ e.address.toNat < 2^34 := by
  unfold access at ok
  cases found : m e.address with
  | none => simp [found] at ok
  | some b =>
    have range := mapped _ _ found
    refine ⟨?_,range⟩
    by_cases w : e.writing = true
    · simp [found,w] at ok
      rw [← ok]
      intro a c ha
      dsimp only at ha
      split at ha
      · subst a; exact range
      · exact mapped a c ha
    · by_cases h : b = e.value
      · simp [found,w,h] at ok
        rwa [← ok]
      · simp [found,w,h] at ok

/-- Successful accesses cannot create memory outside the input image.
Even a store of the previous value needs write permission. -/
theorem accesses (mapped : Mapped m) (ok : applyEvents m log = some t)
    (mask : ∀ a b, MemoryEvent.mk true a b ∈ log → permitted i a) :
    Mapped t ∧ log.all allowed = true := by
  induction log generalizing m with
  | nil =>
    have eq : m = t := Option.some.inj ok
    exact ⟨eq ▸ mapped,rfl⟩
  | cons e es ih =>
    rw [OperationalStep.next] at ok
    cases done : access m e with
    | none => rw [done] at ok; cases ok
    | some u =>
      rw [done,Option.bind_some] at ok
      obtain ⟨next,lo,hi⟩ := byte mapped done
      obtain ⟨last,all⟩ := ih next ok (fun a b h => mask a b (List.mem_cons_of_mem e h))
      refine ⟨last,?_⟩
      rw [List.all_cons,Bool.and_eq_true]
      refine ⟨decide_eq_true ⟨lo,hi,?_⟩,all⟩
      intro dir
      have h := mask e.address e.value (by rw [← dir]; exact List.mem_cons_self)
      unfold permitted at h
      omega

variable {body : Normal} {v : Nat → View} {fixed : Bytes} {x y : Banks} {w : Nat}

theorem domain (valid : Consistent body) (ref : Recorded body v fixed)
    (loaded : Mapped (v 0).mem) (hi : i ≤ 20069979) : Mapped (v i).mem := by
  induction i with
  | zero => exact loaded
  | succ i ih =>
    obtain ⟨word,_,ok,mask⟩ := ref.next i hi
    exact (accesses (ih (by omega)) (valid _ _ _ ok) mask).1

theorem aligned : HiddenRegisters.sites.all (fun k => decide (k.1 % 4 = 0)) = true := by decide

theorem acceptance (valid : Consistent body) (ref : Recorded body v fixed)
    (loaded : Mapped (v 0).mem) (hi : i < 20069979)
    (fetch : HiddenSupport.fetch (v i) = some w) :
    accepts (v i).pc (body (v i) w).1 = true := by
  obtain ⟨word,read,ok,mask⟩ := ref.next i hi
  obtain rfl := Option.some.inj (read.symm.trans fetch)
  have hit : (v i).pc.toNat ∈ RetailTrace.stream RetailTraceData.pieces := by
    rw [← ref.pcs]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have pcs := RetailTrace.listed RetailFetch.inventory RetailFetch.bounds hit
  obtain ⟨⟨pc,k⟩,site,loc⟩ := List.mem_map.mp pcs
  change pc = (v i).pc.toNat at loc
  subst pc
  have range : 0x100174000 ≤ (v i).pc.toNat ∧ (v i).pc.toNat+4 ≤ 0x1001baa48 :=
    of_decide_eq_true (List.all_eq_true.mp SeededSupport.codeRange _ site)
  have align : (v i).pc.toNat % 4 = 0 :=
    of_decide_eq_true (List.all_eq_true.mp aligned _ site)
  rw [accepts,Bool.and_eq_true]
  exact ⟨decide_eq_true (by omega),
    (accesses (domain valid ref loaded (Nat.le_of_lt hi)) (valid _ _ _ ok) mask).2⟩

/-- A byte that passed the data guard maps to itself and, for stores,
has the writable and execute-never flags in the expected descriptor. -/
theorem permission (h : allowed e = true) :
    ∃ lo hi, RetailMonitor.translate boot e.address.toNat lo hi = e.address.toNat ∧
      (e.writing = true →
        let d := RetailMonitor.word boot (index e.address.toNat lo hi)
        RetailMonitor.writable d = true ∧ RetailMonitor.executable d = false) := by
  rw [allowed,decide_eq_true_eq] at h
  obtain ⟨lo,hi,w⟩ := h
  obtain ⟨same,rwbit,exe⟩ := RetailMonitor.mapping _ lo hi
  refine ⟨lo,hi,same,?_⟩
  intro dir
  exact ⟨rwbit.trans (decide_eq_true (w dir)),exe.trans (decide_eq_false (by specialize w dir; omega))⟩

inductive Probe where
  | field (r : Field)
  | entry (k : TableByte)
  deriving DecidableEq

def Probe.root : Probe → Root
  | .field r => .control r
  | .entry k => .physical (address k)

def Probe.value : Probe → Nat
  | .field r => baseline r
  | .entry k => boot k

/-- This function is only used on addresses that pass the range guard. -/
def offset (a : Addr) (j : Fin 8) : TableByte :=
  ⟨8*((a.toNat / 2^30 - 4) % 12) + j.val,by omega⟩

def descriptor (a : Addr) : List Probe :=
  (List.finRange 8).map (fun j => .entry (offset a j))

def probes (pc : Addr) (events : List MemoryEvent) : List Probe :=
  (List.finRange 44).map Probe.field ++ descriptor pc ++
    events.flatMap (fun d => descriptor d.address)

/-- The probe selects exactly the row used by the word proof and the
physical byte at TTBR0 + 8 * block number + byte offset. -/
theorem row {a : Addr} (lo : 2^32 ≤ a.toNat) (hi : a.toNat < 2^34) (j : Fin 8) :
    (offset a j).val = 8*(index a.toNat lo hi).val + j.val ∧
    (address (offset a j)).toNat = 0x40000000 + 8*(a.toNat / 2^30) + j.val := by
  have idx : a.toNat / 2^30 - 4 < 12 := by omega
  simp only [address,offset,index,BitVec.toNat_ofNat,Nat.mod_eq_of_lt idx]
  refine ⟨trivial,?_⟩
  rw [Nat.mod_eq_of_lt (by omega)]
  have lower : 4 ≤ a.toNat / 2^30 := by omega
  omega

theorem coverage (pc : Addr) (events : List MemoryEvent) :
    (∀ r, Probe.field r ∈ probes pc events) ∧
    (∀ j, Probe.entry (offset pc j) ∈ probes pc events) ∧
    ∀ d ∈ events, ∀ j, Probe.entry (offset d.address j) ∈ probes pc events := by
  have inRow (a : Addr) (j : Fin 8) : Probe.entry (offset a j) ∈ descriptor a :=
    List.mem_map.mpr ⟨j,by simp,rfl⟩
  unfold probes
  refine ⟨fun r => List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨r,by simp,rfl⟩)),
    fun j => List.mem_append_left _ (List.mem_append_right _ (inRow pc j)),?_⟩
  intro d hit j
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨d,hit,inRow _ j⟩)

def guard : List Probe → Script → Script
  | [], rest => rest
  | p::ps, rest =>
    .issue (.read p.root 0)
      (.branch (fun f => decide (f.tmp 0 = p.value)) (guard ps rest) .trap)

def reads : List Probe → List Event
  | [] => []
  | p::ps => .read p.root p.value :: .branch true :: reads ps

theorem guardedStep (p : Probe) (ps : List Probe) (s : Slots) (rest : Script)
    (ok : x.read p.root = p.value) :
    execute [] (guard (p::ps) rest) (s,x) =
      let q := execute [] (guard ps rest) (s.temp 0 p.value,x)
      (Event.read p.root p.value :: .branch true :: q.1,q.2) := by
  simp only [guard,execute,tick,join,ok,Slots.file,Slots.temp,if_true,decide_true]
  rfl

theorem rejected {p : Probe} {ps : List Probe} (s : Slots) (rest : Script)
    (member : p ∈ ps) (bad : x.read p.root ≠ p.value) :
    (execute [] (guard ps rest) (s,x)).2 = none := by
  induction ps generalizing s with
  | nil => cases member
  | cons q qs ih =>
    by_cases ok : x.read q.root = q.value
    · rw [guardedStep _ _ _ _ ok]
      apply ih
      rcases List.mem_cons.mp member with rfl | m
      · exact False.elim (bad ok)
      · exact m
    · simp [guard,execute,tick,join,Slots.file,Slots.temp,ok]

def Pinned (x : Banks) (ps : List Probe) : Prop :=
  ∀ p ∈ ps, x.read p.root = p.value

theorem pinned (initial : configured x) (ps : List Probe) : Pinned x ps := by
  intro p _
  cases p with
  | field r => exact initial.1 r
  | entry k => exact initial.2 k

theorem preflight (ps : List Probe) (initial : Pinned x ps) {s : Slots} {u : View}
    (bytes : applyEvents s.v.mem log = some u.mem) :
    execute [] (guard ps (check log (complete (some u)))) (s,x) =
      (reads ps ++ log.map Event.memory, some ⟨u,x⟩) := by
  induction ps generalizing s with
  | nil =>
    rw [guard,OperationalNormal.events bytes]
    simp only [complete,execute,tick,join,List.append_nil]
    rfl
  | cons p ps ih =>
    rw [guardedStep _ _ _ _ (initial _ List.mem_cons_self),
      ih (s := s.temp 0 p.value) (fun q h => initial q (List.mem_cons_of_mem p h)) bytes]
    rfl

theorem abort (ps : List Probe) (s : Slots) (bank : Banks) (log : List MemoryEvent) :
    (execute [] (guard ps (check log .trap)) (s,bank)).2 = none := by
  induction ps generalizing s with
  | nil => exact OperationalNormal.trapped s bank log
  | cons p ps ih =>
    by_cases ok : bank.read p.root = p.value
    · rw [guardedStep _ _ _ _ ok]
      exact ih _
    · exact rejected _ _ List.mem_cons_self ok

def guarded (body : Normal) : Program := fun v w =>
  let log := (body v w).1
  let rest := check log (complete (body v w).2)
  ⟨[],if accepts v.pc log then guard (probes v.pc log) rest else .trap⟩

theorem sourced (body : Normal) : Sourced (guarded body) := by
  intro u word fetch
  simp only [guarded]
  split
  · generalize probes u.pc (body u word).1 = ps
    induction ps with
    | nil => exact OperationalNormal.sourced body u word fetch
    | cons p ps ih =>
      refine ⟨?_,ih,trivial⟩
      intro k eq
      rw [← Option.some.inj eq]
      cases p <;> trivial
  · trivial

theorem blocked {s : CPU} (fetch : HiddenSupport.fetch s.view = some w)
    (bad : accepts s.view.pc (body s.view w).1 = false) :
    (machine (guarded body)).step s = none := by
  by_cases mode : s.banks.control 27 = 0 <;>
    simp [machine,cycle,mode,afterFetch,fetch,guarded,bad,execute]

theorem mismatch {s : CPU} (fetch : HiddenSupport.fetch s.view = some w)
    {p : Probe} (hit : p ∈ probes s.view.pc (body s.view w).1)
    (bad : s.banks.read p.root ≠ p.value) :
    (machine (guarded body)).step s = none := by
  cases h : accepts s.view.pc (body s.view w).1 with
  | false => exact blocked fetch h
  | true =>
    by_cases mode : s.banks.control 27 = 0
    · simp only [machine,cycle,mode,if_true,afterFetch,fetch,guarded,h]
      exact rejected _ _ hit bad
    · simp [machine,cycle,mode]

theorem accepted {s : CPU} {u : View}
    (valid : Consistent body)
    (initial : Pinned s.banks (probes s.view.pc (body s.view w).1))
    (fetch : HiddenSupport.fetch s.view = some w)
    (ok : (body s.view w).2 = some u) (pass : accepts s.view.pc (body s.view w).1 = true) :
    cycle (guarded body) s =
      (.read (.control 27) 0 :: (reads (probes s.view.pc (body s.view w).1) ++
        (body s.view w).1.map Event.memory), some ⟨u,s.banks⟩) := by
  have mode : s.banks.control 27 = 0 := initial _ ((coverage _ _).1 27)
  simp only [cycle,mode,if_true,afterFetch,fetch,guarded,ok,pass]
  rw [preflight (u := u) (s := slots s.view) (log := (body s.view w).1)
    _ initial (valid s.view w u ok)]

/-- Local conditions are necessary as well as sufficient for a committed
instruction. Unread descriptors are unrestricted. -/
theorem successor (valid : Consistent body) (s t : CPU) :
    (machine (guarded body)).step s = some t ↔
    ∃ word, HiddenSupport.fetch s.view = some word ∧
      accepts s.view.pc (body s.view word).1 = true ∧
      Pinned s.banks (probes s.view.pc (body s.view word).1) ∧
      (body s.view word).2 = some t.view ∧ t.banks = s.banks := by
  constructor
  · intro done
    have mode : s.banks.control 27 = 0 := by
      apply Classical.byContradiction
      intro bad
      simp [machine,cycle,bad] at done
    cases fetch : HiddenSupport.fetch s.view with
    | none => simp [machine,cycle,mode,afterFetch,fetch] at done
    | some word =>
      have pass : accepts s.view.pc (body s.view word).1 = true := by
        cases test : accepts s.view.pc (body s.view word).1 with
        | true => rfl
        | false => rw [blocked fetch test] at done; cases done
      have pin : Pinned s.banks (probes s.view.pc (body s.view word).1) := by
        intro p member
        apply Classical.byContradiction
        intro bad
        rw [mismatch fetch member bad] at done
        cases done
      cases ok : (body s.view word).2 with
      | none =>
        simp only [machine,cycle,mode,if_true,afterFetch,fetch,guarded,pass,ok,complete,
          abort] at done
        cases done
      | some u =>
        change (cycle _ _).2 = _ at done
        rw [accepted valid pin fetch ok pass] at done
        cases done
        exact ⟨word,rfl,pass,pin,ok,rfl⟩
  · rintro ⟨word,fetch,pass,pin,ok,equal⟩
    change (cycle _ _).2 = _
    rw [accepted valid pin fetch ok pass,← equal]

theorem preflightWrites (ps : List Probe) (es : List Event) (a : Addr) :
    touched (reads ps ++ es) a ↔ touched es a := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [reads,List.cons_append]
    simp [touched] at ih ⊢
    exact ih

theorem reference (valid : Consistent body) (ref : Recorded body v fixed)
    (loaded : Mapped (v 0).mem) (initial : configured x) :
    Reference (guarded body) (lift v x) fixed := by
  refine ⟨funext initial.2,OperationalRetail.counters v initial,?_,?_,
    ref.input,ref.entry,ref.seen,ref.code,ref.pcs⟩
  · intro k hi
    obtain ⟨word,fetch,ok,_⟩ := ref.next k hi
    exact congrArg Prod.snd (accepted (s := lift v x k) valid (pinned initial _) fetch ok
      (acceptance valid ref loaded hi fetch))
  · intro k hi a write
    obtain ⟨word,fetch,ok,mask⟩ := ref.next k hi
    rw [writes,accepted (s := lift v x k) valid (pinned initial _) fetch ok
      (acceptance valid ref loaded hi fetch)] at write
    have head (es : List Event) :
        touched (.read (.control 27) 0 :: es) a ↔ touched es a := by simp [touched]
    rw [head,preflightWrites] at write
    simp [touched,lift] at write
    obtain ⟨b,hit⟩ := write
    exact mask a b hit

theorem publication (valid : Consistent body) (ref : Recorded body v fixed)
    (loaded : Mapped (v 0).mem) (initial : configured x)
    (variation : VaryOnly excluded x.cells y.cells) (j : Fin 96) :
    (atStep (machine (guarded body)) (lift v y 0) 20069979).view.mem
      (BitVec.ofNat 64 (0x330000fa0+j.val)) =
    some (RetailResult.byteAt (BlockedChain.publish
      (RetailResult.result RetailSeed.million).outcome.totals) j.val) :=
  SeededSupport.publication (OperationalRetail.transfer (a := lift v y 0) (sourced body)
    (reference valid ref loaded initial) rfl variation).1 j

/-- Stronger for this checked interpreter: all banks outside the pinned
controls and descriptor bytes are arbitrary. This does not assert that
another ISA implementation reads only these banks. -/
theorem independent (valid : Consistent body) (ref : Recorded body v fixed)
    (loaded : Mapped (v 0).mem) (initial : configured x) (j : Fin 96) :
    (atStep (machine (guarded body)) (lift v x 0) 20069979).view.mem
      (BitVec.ofNat 64 (0x330000fa0+j.val)) =
    some (RetailResult.byteAt (BlockedChain.publish
      (RetailResult.result RetailSeed.million).outcome.totals) j.val) :=
  publication valid ref loaded initial (fun _ _ => rfl) j

theorem controls :
    accepts 0x100177628 [⟨false,0x100177628,0⟩,⟨true,0x330000fa0,1⟩] = true ∧
    accepts 0x100177629 [] = false ∧ accepts 0x140000000 [] = false ∧
    accepts 0x100177628 [⟨true,0x100177628,0⟩] = false ∧
    accepts 0x100177628 [⟨false,0x3ffffffff,0⟩,⟨false,0x400000000,0⟩] = false ∧
    accepts 0x100177628 [⟨false,0x40000020,0⟩] = false := by decide

#print axioms byte
#print axioms accesses
#print axioms domain
#print axioms aligned
#print axioms acceptance
#print axioms permission
#print axioms row
#print axioms coverage
#print axioms guardedStep
#print axioms rejected
#print axioms pinned
#print axioms preflight
#print axioms abort
#print axioms sourced
#print axioms blocked
#print axioms mismatch
#print axioms accepted
#print axioms successor
#print axioms preflightWrites
#print axioms reference
#print axioms publication
#print axioms independent
#print axioms controls
end NiuePay.OperationalGuard
