import RetailTransfer

/-! Coalescing the per-byte descriptor checks into one access per monitor
unit preserves the selected descriptor. Check the pinned thirteen spans
once at entry. A successful packet's byte count is bounded by its wire
encoding and all addresses are inside those spans. No inspected unit can
straddle a block boundary even when a load's byte order is reversed. -/
namespace NiuePay.RetailCoalescing
open RetailMonitor (area)
open RetailBytes (Image Request readByte transact stores requests request perform)
open RetailDecode (Effect Transfer addressOffset)
open RetailPacket (Run Valid)
open RetailRunner (octet State)
set_option autoImplicit false
set_option maxHeartbeats 8000000

/-- Explicit check on the parsed input. No values or layout information
from the end of the run are needed. -/
def layout (s : State) : Bool :=
  s.regions.toList.map (fun obj => (obj.lo,obj.bytes.size)) == RetailBoot.spans

def Located (a : Nat) : Prop :=
  ∃ r : Fin 13, (area r).1 ≤ a ∧ a < (area r).1 + (area r).2

def Confined (m : Image) : Prop :=
  ∀ a x, readByte m a = some x → Located a

theorem geometry : ∀ r : Fin 13,
    let k := (area r).1 / 2^30
    k * 2^30 + 512 ≤ (area r).1 ∧
    (area r).1 + (area r).2 + 512 ≤ (k+1) * 2^30 := by decide

variable {s u : State} {m n : Image} {r : Request} {rs : List Request}

theorem entry (ok : layout s = true) : Confined s.regions := by
  rw [layout,beq_iff_eq] at ok
  intro a x found
  unfold readByte at found
  split at found <;> try contradiction
  rename_i obj hit
  have member : obj ∈ s.regions.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit)
  have inSpan : (obj.lo,obj.bytes.size) ∈ RetailBoot.spans := by
    rw [← ok]
    exact List.mem_map.mpr ⟨obj,member,rfl⟩
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp inSpan
  have hi : i < 13 := (List.getElem?_eq_some_iff.mp slot).choose
  have row : area ⟨i,hi⟩ = (obj.lo,obj.bytes.size) := by
    simp only [area,List.getD,slot,Option.getD_some]
  split at found <;> try contradiction
  have upper : a-obj.lo < obj.bytes.size := (List.getElem?_eq_some_iff.mp
    (show obj.bytes.data.toList[a-obj.lo]? = some x from by simpa using found)).choose
  refine ⟨⟨i,hi⟩,?_⟩
  rw [row]
  exact ⟨by assumption,by dsimp; omega⟩

theorem single (initial : Confined m) (done : transact m r = some n) :
    Confined n ∧ Located r.address := by
  unfold transact at done
  split at done <;> try contradiction
  split at done
  · obtain ⟨old,_,all⟩ := stores done
    obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp old
    have here := initial _ _ hit
    refine ⟨?_,here⟩
    intro a x found
    rw [all] at found
    split at found
    · subst a; exact here
    · exact initial a x found
  · split at done <;> try contradiction
    rename_i found
    cases done
    exact ⟨initial,initial _ _ found⟩

theorem ordered (initial : Confined m) (done : rs.foldlM transact m = some n) :
    Confined n ∧ ∀ q ∈ rs, Located q.address := by
  induction rs generalizing m with
  | nil =>
    have eq : m = n := Option.some.inj done
    exact ⟨eq ▸ initial, fun _ h => by cases h⟩
  | cons r rs ih =>
    change (transact m r).bind (fun x => rs.foldlM transact x) = some n at done
    cases h : transact m r with
    | none => rw [h] at done; cases done
    | some t =>
      rw [h,Option.bind_some] at done
      obtain ⟨next,here⟩ := single initial h
      obtain ⟨last,tail⟩ := ih next done
      refine ⟨last,?_⟩
      intro q hit
      obtain rfl | later := List.mem_cons.mp hit
      · exact here
      · exact tail _ later

variable {raw : ByteArray} {states : Nat → State} {fixed : SegmentRetail.Bytes}
variable {i k idx w : Nat} {e : Effect} {t : Transfer}

theorem step (initial : Confined s.regions) (h : Valid raw s u idx w e) :
    Confined u.regions ∧ ∀ q ∈ requests e.data, Located q.address := by
  have done := h.next
  unfold RetailBackend.advance at done
  cases hw : RetailBackend.word s.toState with
  | none => simp [hw] at done
  | some word =>
    cases hd : RetailBackend.decode s.toState word with
    | none => simp [hw,hd] at done
    | some z =>
      simp only [hw,hd,Option.bind_eq_bind,Option.bind_some] at done
      split at done <;> try contradiction
      cases hm : perform s.regions z.data with
      | none => rw [hm] at done; cases done
      | some mem =>
        rw [hm] at done
        have eq := Option.some.inj done
        have regions : mem = u.regions := congrArg (fun v => v.2.2.regions) eq
        have effect : z = e := congrArg (fun v => v.2.1) eq
        rw [← effect,← regions]
        exact ordered initial hm

theorem confined (run : Run raw states fixed) (checked : layout (states 0) = true)
    (hi : idx ≤ 20069979) : Confined (states idx).regions := by
  induction idx with
  | zero => exact entry checked
  | succ j ih =>
    obtain ⟨_,_,h⟩ := RetailPacket.sound (run.next j hi)
    exact (step (ih (by omega)) h).1

def leader (t : Transfer) (i : Nat) := i / t.unitBytes * t.unitBytes

theorem unit (h : Valid raw s u idx w e) (data : e.data = some t) (hi : i < t.bytes) :
    leader t i ≤ i ∧ leader t i % t.unitBytes = 0 ∧ leader t i < 256 ∧
      addressOffset t i < 512 := by
  have check := h.data
  rw [data] at check
  obtain ⟨_,count,_,_,divided,_⟩ := RetailTransfer.transfer.mp check
  rw [count] at divided
  have small : t.bytes < 256 := by
    rw [← count]
    exact UInt8.toNat_lt _
  have width : t.unitBytes ≤ t.bytes := by
    by_cases wide : t.bytes < t.unitBytes
    · rw [Nat.mod_eq_of_lt wide] at divided
      omega
    · omega
  have head := Nat.div_mul_le_self i t.unitBytes
  unfold leader addressOffset
  refine ⟨head,by simp,by omega,?_⟩
  split <;> omega

private theorem inLog (data : e.data = some t) (hi : i < t.bytes) :
    request t i ∈ requests e.data := by
  rw [data,requests]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

/-- The start of the transfer unit and the actual byte, in either
address order, lie in the same identity block. -/
theorem block (initial : Confined s.regions) (h : Valid raw s u idx w e)
    (data : e.data = some t) (hi : i < t.bytes) :
    let a := (request t i).address
    2^32 ≤ a ∧ a < 2^34 ∧ (t.address + leader t i) / 2^30 = a / 2^30 := by
  obtain ⟨r,lo,high⟩ := (step initial h).2 _ (inLog data hi)
  have range := RetailMonitor.geometry.2.2.2.1 r
  have margin := geometry r
  obtain ⟨_,_,nearby,small⟩ := unit h data hi
  change (area r).1 ≤ t.address + addressOffset t i at lo
  change t.address + addressOffset t i < _ at high
  dsimp only [request]
  omega

def reverseByte (j : Fin 8) : Fin 8 := ⟨7-j.val,by omega⟩

/-- A single descriptor for the unit covers the preflight probe at every
byte of that unit. The packet records offsets from TTBR0 in descending
order. The graph uses absolute physical byte addresses. -/
def Covered (raw : ByteArray) (s : State) (e : Effect) (t : Transfer) (i : Nat) : Prop :=
  let a := (RetailRefinement.event (request t i)).address
  let pc := (RetailRefinement.view s.toState).pc
  ∃ q, s.pos+16+12 ≤ q ∧ q+8 < s.pos+16+octet raw (s.pos+12) ∧
    RetailTransfer.Walk raw q t (leader t i) ∧
    ∀ j : Fin 8,
      let id := OperationalGuard.offset a (reverseByte j)
      OperationalGuard.Probe.entry id ∈ OperationalGuard.probes pc (RetailISA.events e.data) ∧
      (RetailMonitor.address id).toNat = 0x40000000 + octet raw (q+j.val)

theorem coalesced (initial : Confined s.regions) (h : Valid raw s u idx w e)
    (data : e.data = some t) (hi : i < t.bytes) :
    Covered raw s e t i := by
  obtain ⟨before,start,_,_⟩ := unit h data hi
  obtain ⟨_,_,_,_,q,cursor,walk,endBound,_⟩ :=
    RetailTransfer.packet h data (Nat.lt_of_le_of_lt before hi)
  rw [RetailTransfer.addr,if_pos start] at endBound
  have tags := walk start
  obtain ⟨lo,high,same⟩ := block initial h data hi
  have addr : (RetailRefinement.event (request t i)).address.toNat = (request t i).address :=
    Nat.mod_eq_of_lt (by omega)
  have hit : RetailRefinement.event (request t i) ∈ RetailISA.events e.data := by
    rw [← RetailRefinement.projection]
    exact List.mem_map.mpr ⟨_,inLog data hi,rfl⟩
  refine ⟨q,cursor,endBound,tags,?_⟩
  intro j
  refine ⟨(OperationalGuard.coverage _ _).2.2 _ hit (reverseByte j),?_⟩
  dsimp only
  rw [(OperationalGuard.row (a := (RetailRefinement.event (request t i)).address)
    (by rwa [addr]) (by rwa [addr]) (reverseByte j)).2,addr,tags j.val j.isLt,
    RetailTransfer.root,Nat.shiftRight_eq_div_pow,same]
  simp only [reverseByte]
  omega

theorem execution (run : Run raw states fixed) (checked : layout (states 0) = true)
    (hi : idx < 20069979) :
    ∃ w e, Valid raw (states idx) (states (idx+1)) idx w e ∧
      ∀ t, e.data = some t → ∀ i, i < t.bytes → Covered raw (states idx) e t i := by
  obtain ⟨word,effect,ok⟩ := RetailPacket.sound (run.next idx hi)
  exact ⟨word,effect,ok,fun _ data _ member =>
    coalesced (confined run checked (Nat.le_of_lt hi)) ok data member⟩

#print axioms geometry
#print axioms entry
#print axioms single
#print axioms ordered
#print axioms step
#print axioms confined
#print axioms unit
#print axioms block
#print axioms coalesced
#print axioms execution
end NiuePay.RetailCoalescing
