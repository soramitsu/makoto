import ShaSlotAddress
namespace Norito.Release.ShaSlot
open Norito.Release.StoreEffects

def assigns (old new : Nat → W) (rd : Nat) (v : W) :=
  new rd = v ∧ ∀ i, rd ≠ i → new i = old i

/-- Concrete register effects of the projection. An erased result may contain any
    64-bit data. Pointer additions and the SHA-512 alignment mask keep their operands. -/
def effect (c : Change) (old new : Nat → W) : Prop :=
  match c with
  | .forget ds => ∀ i, i ∉ ds → new i = old i
  | .constant rd n => assigns old new rd (BitVec.ofNat 64 n)
  | .plus rd rn k => assigns old new rd (old rn + BitVec.ofInt 64 k)
  | .stackPair delta load =>
    new 31 = old 31 + BitVec.ofInt 64 delta ∧
    ∀ i, i ≠ 31 → (load = true → i ≠ 28 ∧ i ≠ 27) → new i = old i
  | .sum rd rn rm => assigns old new rd (old rn + old rm)
  | .aligned rd rn => assigns old new rd (old rn &&& 0xfffffffffffffff8)

theorem setFact {stack state r old new d v} (invariant : representsRegs stack state r old)
    (here : represents stack state v (new d)) (rest : ∀ i, d ≠ i → new i = old i) :
    representsRegs stack state (r.set! d v) new := by
  intro i
  by_cases bound : i < r.size
  · have after : i < (r.set! d v).size := by simpa using bound
    rw [getElem!_pos (r.set! d v) i after]
    simp only [Array.set!_eq_setIfInBounds,Array.getElem_setIfInBounds bound]
    split
    · next eq => simpa [←eq] using here
    · next ne => simpa [rest _ ne,getElem!_pos r i bound] using invariant i
  · have outside : ¬i < (r.set! d v).size := by simpa using bound
    rw [getElem!_neg (r.set! d v) i outside]
    trivial

theorem forgetFacts {stack state r old new} (rs : List Nat) (inv : representsRegs stack state r old)
    (eff : ∀ i, i ∉ rs → new i = old i) :
    representsRegs stack state (rs.foldl (fun a d => a.set! d .unknown) r) new := by
  induction rs generalizing r old with
  | nil => simpa [representsRegs,funext fun i => eff i (by simp)] using inv
  | cons d ds ih =>
    let middle := fun i => if d = i then new i else old i
    have first : representsRegs stack state (r.set! d .unknown) middle :=
      setFact inv (by trivial) (by intro i h; simp [middle,h])
    apply ih first
    intro i outside
    by_cases h : d = i
    · simp [middle,h]
    · simpa [middle,h] using eff i (by simp_all [ne_comm])

theorem stepRegs {stack state regs old new} (c : Change)
    (inv : representsRegs stack state regs old) (eff : effect c old new) :
    representsRegs stack state (step c regs) new := by
  cases c with
  | forget rs => exact forgetFacts rs inv eff
  | constant rd n => exact setFact inv eff.1 eff.2
  | plus rd rn k =>
    apply setFact inv _ eff.2
    rw [eff.1]
    exact adds (inv rn) k
  | stackPair delta load =>
    let middle := fun i => if i = 31 then new i else old i
    have privateSP : representsRegs stack state (regs.set! 31 (add regs[31]! delta)) middle := by
      apply setFact inv
      · simpa [middle,eff.1] using adds (inv 31) delta
      · intro i hi; simp [middle, Ne.symm hi]
    cases load with
    | false =>
      have same : new = middle := by
        funext i
        by_cases q : i = 31
        · simp [middle,q]
        · simpa [middle,q] using eff.2 i q (by simp)
      simpa [step,same] using privateSP
    | true =>
      apply forgetFacts [28,27] privateSP
      intro i keep
      by_cases q : i = 31
      · simp [middle,q]
      · simpa [middle,q] using eff.2 i q (by simp_all)
  | sum rd rn rm =>
    apply setFact inv _ eff.2
    cases h : regs[rm]! with
    | number n =>
      have idx := inv rm
      simp [represents,h] at idx
      rw [eff.1,idx]
      simpa using adds (inv rn) (n : Int)
    | unknown | stack | state => trivial
  | aligned rd rn =>
    apply setFact inv _ eff.2
    cases h : regs[rn]! with
    | number n =>
      have input := inv rn
      simp [represents,h] at input
      change new rd = BitVec.ofNat 64 (BitVec.ofNat 64 n &&& (0xfffffffffffffff8 : BitVec 64)).toNat
      rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,eff.1,input]
    | unknown | stack | state => trivial

end Norito.Release.ShaSlot
