import DeferredStores
import RecordMemory

/-!
Connect the deferred machine's physical record to the caller's 96-byte
serialization. A successful read fixes each input byte. At return the
readback and the outside-frame condition determine the complete record
memory, even when the input and output totals happen to coincide.
-/
namespace NiuePay.A64.Deferred.Record
open NiuePay.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem splitPair {u v : Nat} {a c : BitVec u} {b d : BitVec v} :
    a ++ b = c ++ d ↔ a = c ∧ b = d := by
  constructor
  · intro eq
    constructor
    · simpa only [BitVec.extractLsb'_append_eq_left] using
        congrArg (fun w : BitVec (u+v) => w.extractLsb' v u) eq
    · simpa only [BitVec.extractLsb'_append_eq_right] using
        congrArg (fun w : BitVec (u+v) => w.extractLsb' 0 v) eq
  · rintro ⟨rfl,rfl⟩
    rfl

variable {m post : Bytes.Memory} {x : Bytes.Call} {t : Totals} {p w : Word}

theorem stored (rd : Bytes.read64 m p = some w) (fit : p.toNat + 8 ≤ 2^64) :
    Bytes.Stored m p.toNat w := by
  have packed : Bytes.lane w 7 ++ Bytes.lane w 6 ++ Bytes.lane w 5 ++ Bytes.lane w 4 ++
      Bytes.lane w 3 ++ Bytes.lane w 2 ++ Bytes.lane w 1 ++ Bytes.lane w 0 = w := by
    unfold Bytes.lane
    repeat' (rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'] <;> try rfl)
    exact BitVec.extractLsb'_eq_self
  simp only [Bytes.read64, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at rd
  obtain ⟨b0,h0,b1,h1,b2,h2,b3,h3,b4,h4,b5,h5,b6,h6,b7,h7,h⟩ := rd
  rw [← packed] at h
  obtain ⟨u1,rfl⟩ := splitPair.mp h
  obtain ⟨u2,rfl⟩ := splitPair.mp u1
  obtain ⟨u3,rfl⟩ := splitPair.mp u2
  obtain ⟨u4,rfl⟩ := splitPair.mp u3
  obtain ⟨u5,rfl⟩ := splitPair.mp u4
  obtain ⟨u6,rfl⟩ := splitPair.mp u5
  obtain ⟨rfl,rfl⟩ := splitPair.mp u6
  intro i hi
  have eq := Bytes.offsetExact (p := p) (k := i) (by omega)
  rw [← eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem opening (rep : RecordMemory.Represents m (x.x 0) t) : Bytes.Opening m x t := by
  intro k w hw
  have slot : k ∈ RecordMemory.slots ∧ RecordMemory.field t k = w := by
    unfold field at hw
    split at hw <;> cases hw <;> exact ⟨by decide, rfl⟩
  have read : Bytes.read64 m (ColumnMemory.offset (x.x 0) k) = some w := by
    rw [← slot.2]
    exact rep.wordAt slot.1
  have physical := stored read (rep.toValid.word slot.1).2.2
  rw [rep.toValid.address ((RecordMemory.slot_iff _).mp slot.1).1] at physical
  exact physical

private theorem readField {k : Nat} (out : Bytes.readOpening post x = some t)
    (hk : k ∈ RecordMemory.slots) :
    Bytes.read64 post (ColumnMemory.offset (x.x 0) k) = some (RecordMemory.field t k) := by
  simp only [Bytes.readOpening, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at out
  obtain ⟨m,hm,sh,hsh,sl,hsl,ch,hch,cl,hcl,wh,hwh,wl,hwl,p,hp,
          qh,hqh,ql,hql,ph,hph,pl,hpl,rfl⟩ := out
  simp [RecordMemory.slots] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hm
  · exact hsh
  · exact hsl
  · exact hch
  · exact hcl
  · exact hwh
  · exact hwl
  · exact hp
  · exact hqh
  · exact hql
  · exact hph
  · exact hpl

theorem image (valid : RecordMemory.Valid (x.x 0)) (out : Bytes.readOpening post x = some t)
    (outside : Stores.Outside m post x 0 96) :
    post = RecordMemory.writeFields m (x.x 0) t RecordMemory.slots := by
  funext q
  rw [RecordMemory.byteImage valid m t (.refl _)]
  split
  · rename_i inside
    let k := RecordMemory.wordOffset (q.toNat - (x.x 0).toNat)
    have hk : k ∈ RecordMemory.slots := by
      rw [RecordMemory.slot_iff]
      unfold k RecordMemory.wordOffset
      omega
    have data := stored (readField out hk) (valid.word hk).2.2
    rw [valid.address ((RecordMemory.slot_iff k).mp hk).1] at data
    have pos : (x.x 0).toNat + k + (q.toNat - (x.x 0).toNat) % 8 = q.toNat := by
      unfold k RecordMemory.wordOffset
      omega
    have byte := data ((q.toNat - (x.x 0).toNat) % 8) (Nat.mod_lt _ (by decide))
    rw [pos, BitVec.ofNat_toNat, BitVec.setWidth_eq] at byte
    exact byte
  · exact outside q (by omega)

#print axioms stored
#print axioms opening
#print axioms image
end NiuePay.A64.Deferred.Record
