import CallbackRecorder

/-! The 97-slot loop in step_save, including copies into stream.before.
Only the initialized portion of the output buffer needs a byte premise. -/
namespace NiuePay.CallbackBank
open SailObserver CallbackRecorder
open RetailRunner (State little octet)
open RetailPacket (first size)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

abbrev Slots := Nat → Nat
abbrev Row := Nat × Nat

def scan (now : Slots) : List Nat → Slots → Slots × List Row
  | [], old => (old,[])
  | j::js,old =>
    if old j = now j then scan now js old else
    let rest := scan now js (fun i => if i = j then now j else old i)
    (rest.1,(j,now j)::rest.2)

def delta (old now : Slots) (js : List Nat) : List Row :=
  (js.filter (fun i => decide (old i ≠ now i))).map (fun i => (i, now i))

theorem loop (now : Slots) (js : List Nat) (old : Slots) (distinct : js.Nodup) :
    (scan now js old).2 = delta old now js ∧
    ∀ i, (scan now js old).1 i = if i ∈ js then now i else old i := by
  induction js generalizing old with
  | nil => simp [scan,delta]
  | cons j js ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    by_cases same : old j = now j
    · rw [scan,if_pos same]
      obtain ⟨a,b⟩ := ih old nd
      refine ⟨by simp [a,delta,same],?_⟩
      intro i
      by_cases eq : i = j
      · subst i; simp [b,same]
      · simp [b,eq]
    · rw [scan,if_neg same]
      let next := fun i => if i = j then now j else old i
      obtain ⟨a,b⟩ := ih next nd
      have stable : delta next now js = delta old now js := by
        unfold delta
        congr 1
        apply List.filter_congr
        intro i hi
        have ne : i ≠ j := fun e => fresh (e ▸ hi)
        simp only [next,if_neg ne]
      change (j,now j) :: (scan now js next).2 = _ ∧ ∀ i, (scan now js next).1 i = _
      refine ⟨?_,?_⟩
      · rw [a,stable]; simp [delta,same]
      intro i
      rw [b]
      by_cases eq : i = j
      · subst i; simp [next]
      · simp [next,eq]

def before (s : State) : Slots := RetailDelta.unpacked (RetailBackend.values s.regs)
def capture (s : State) (now : Slots) := scan now (List.range 97) (before s)

theorem refreshed (s : State) (now : Slots) (k : Nat) (hk : k < 97) :
    (capture s now).1 k = now k ∧ (capture s now).2.length ≤ 97 := by
  obtain ⟨list,all⟩ := loop now (List.range 97) (before s) List.nodup_range
  unfold capture
  rw [all,list,if_pos (List.mem_range.mpr hk)]
  refine ⟨rfl,?_⟩
  unfold delta
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

/-- Byte-level copy premise at packet[15] and each (index, uint64_t)
record. Reads, allocation, endianness and I/O are outside the loop. -/
def Written (b : ByteArray) (s : State) (rows : List Row) :=
  size b s = rows.length ∧
  ∀ i row, rows[i]? = some row →
    octet b (first b s+9*i) = row.1 ∧ little b (first b s+9*i+1) 8 = row.2

variable {b : ByteArray} {s : State} {now : Slots}

theorem sampled (out : Written b s (capture s now).2) : bank b s now := by
  unfold capture at out
  rw [(loop now (List.range 97) (before s) List.nodup_range).1] at out
  obtain ⟨len,copy⟩ := out
  have cell : ∀ i, i < size b s → ∃ k, before s k ≠ now k ∧
      octet b (first b s + 9*i) = k ∧ little b (first b s + 9*i+1) 8 = now k := by
    intro i hi
    rw [len] at hi
    have atI := List.getElem?_eq_getElem hi
    have mem := List.mem_of_getElem? atI
    unfold delta at mem
    obtain ⟨k,inList,eq⟩ := List.mem_map.mp mem
    obtain ⟨_,changed⟩ := List.mem_filter.mp inList
    exact ⟨k,of_decide_eq_true changed,copy i (k,now k) (atI.trans (congrArg some eq.symm))⟩
  intro k hk
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro changed
    have mem : (k,now k) ∈ delta (before s) now (List.range 97) :=
      List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr hk,decide_eq_true changed⟩,rfl⟩
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
    have atI := List.getElem?_eq_getElem hi
    rw [eq] at atI
    exact ⟨i,len.symm ▸ hi,(copy i _ atI).1⟩
  · rintro ⟨i,hi,found⟩
    obtain ⟨j,changed,key,_⟩ := cell i hi
    exact (key.symm.trans found) ▸ changed
  · intro i hi found
    obtain ⟨j,_,key,value⟩ := cell i hi
    rw [value,key.symm.trans found]

theorem packet {states : Nat → State} {fixed : SegmentRetail.Bytes}
    {i : Nat} {xs : List Access} {r : Buffer}
    (execution : RetailPacket.Run b states fixed) (pos : i < 20069979)
    (copies : Written b (states i) (capture (states i) now).2)
    (callbacks : run (BitVec.ofNat 64 (states i).pc) start xs = some r)
    (bytes : Flushed b (states i).pos r) :
    ∃ w eff, RetailPacket.Valid b (states i) (states (i+1)) i w eff ∧
      (∀ k, k < 97 → now k =
        RetailDelta.unpacked (RetailDecode.updated eff.writes (RetailBackend.values (states i).regs)) k) ∧
      (List.range' 0 (count b (states i).pos)).map
        (readAt b (states i).pos (BitVec.ofNat 64 (states i).pc)) = xs :=
  CallbackRecorder.packet execution pos (sampled copies) callbacks bytes

#print axioms loop
#print axioms refreshed
#print axioms sampled
#print axioms packet
end NiuePay.CallbackBank
