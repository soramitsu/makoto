import FrameSuccessLink
namespace Norito.Release.FrameSuccess
open Norito.Release.HeaderContract
abbrev Heap := Int → Byte

/-- Project a physical heap onto the caller. The private stack and other unobservable
    ABI locations have a fixed observation, shared before and after the call. -/
def observe (out : Word) (visible : Word → Bool) (unseen : Mem) (m : Heap) : Mem := fun j =>
  if visible j then m ((out+j).toNat : Int) else unseen j

def readInput (src : Int) (n : Nat) (m : Heap) : List Byte :=
  List.ofFn fun j : Fin n => m (src+j.val)

theorem sourceBytes (m : Heap) (src : Int) (d : List Byte)
    (bound : ∀ i < d.length, m (src+i) = atByte d i) : readInput src d.length m = d := by
  apply List.ext_getElem
  · simp [readInput]
  · intro i h₁ h₂
    simp only [readInput,List.getElem_ofFn]
    simpa [atByte,List.getD_eq_getElem?_getD,h₂] using bound i h₂

theorem readOnlyView (out : Word) (visible : Word → Bool) (unseen : Mem) (before after : Heap)
    (unchanged : ∀ i, visible i = true → after ((out+i).toNat : Int) = before ((out+i).toNat : Int)) :
    observe out visible unseen after = observe out visible unseen before := by
  funext i
  by_cases read : visible i = true
  · simpa only [observe,read,if_true] using unchanged i read
  · simp only [observe,if_neg read]

private theorem middleAt (pre d tail : List Byte) (i : Nat) (lo : pre.length ≤ i) (hi : i < pre.length+d.length) :
    atByte (pre++d++tail) i = atByte d (i-pre.length) := by
  let k := i-pre.length
  have eq : i=pre.length+k := by dsimp [k];omega
  rw [List.append_assoc,eq,appendRight,appendLeft _ _ _ (by omega)]
  simp

private theorem outsideMiddle (pre d old tail : List Byte) (same : old.length=d.length) (m : Mem) (i : Word)
    (outside : i.toNat < pre.length ∨ pre.length+d.length ≤ i.toNat) :
    view (pre++d++tail) m i = view (pre++old++tail) m i := by
  simp only [view,List.length_append,same]
  split
  · rcases outside with low | high
    · rw [List.append_assoc,List.append_assoc,appendLeft _ _ _ low,appendLeft _ _ _ low]
    · let k := i.toNat - (pre.length + d.length)
      have eq : i.toNat = (pre++d).length + k := by simp [k];omega
      have lens : (pre++d).length = (pre++old).length := by simp [same]
      rw [eq,appendRight,lens,appendRight]
  · rfl

theorem addWindow (out j : Word) (s n : Nat) (nonwrap : out.toNat+s+n ≤ 2^64) :
    (out.toNat+s ≤ (out+j).toNat ∧ (out+j).toNat < out.toNat+s+n) ↔
      s ≤ j.toNat ∧ j.toNat < s+n := by
  have l := out.isLt; have r := j.isLt
  rw [BitVec.toNat_add]
  by_cases no : out.toNat+j.toNat < 2^64
  · rw [Nat.mod_eq_of_lt no];omega
  · have eq : (out.toNat+j.toNat)%(2^64) = out.toNat+j.toNat-2^64 := by omega
    rw [eq];omega

/-- A physical copy into the payload portion of the caller's output. The byte source
    and every byte outside the destination are taken from the same pre-call heap. -/
theorem copyView (out : Word) (src : Int) (pre prior d tail : List Byte) (outside unseen : Mem)
    (visible : Word → Bool) (before after : Heap)
    (sizes : prior.length = d.length) (nonwrap : out.toNat + pre.length + d.length ≤ 2^64)
    (mapping : observe out visible unseen before = view (pre++prior++tail) outside)
    (loan : ∀ j : Word, pre.length ≤ j.toNat → j.toNat < pre.length+d.length → visible j = true)
    (input : ∀ i < d.length, before (src+i) = atByte d i)
    (copied : ∀ i : Int, 0 ≤ i → i < d.length →
      after (out.toNat+pre.length+i) = before (src+i))
    (same : ∀ j : Word, visible j = true →
      ((out+j).toNat < out.toNat+pre.length ∨ out.toNat+pre.length+d.length ≤ (out+j).toNat) →
        after ((out+j).toNat : Int) = before ((out+j).toNat : Int)) :
    observe out visible unseen after = view (pre++d++tail) outside := by
  funext j
  by_cases inPayload : pre.length ≤ j.toNat ∧ j.toNat < pre.length+d.length
  · let i := j.toNat-pre.length
    have small : i<d.length := by dsimp [i];omega
    have address : (out+j).toNat = out.toNat+pre.length+i := by
      rw [BitVec.toNat_add_of_lt (by omega)];dsimp [i];omega
    have actual := copied i (by omega) (by omega)
    have index : ((out.toNat+pre.length+i : Nat) : Int) = (out.toNat:Int)+pre.length+i := by omega
    simp only [observe,loan j inPayload.1 inPayload.2,if_true,address,index,actual,input i small]
    simp only [view,List.length_append,if_pos (show j.toNat < pre.length+d.length+tail.length by omega),middleAt _ _ _ _ inPayload.1 inPayload.2]
    rfl
  · have miss : j.toNat < pre.length ∨ pre.length+d.length ≤ j.toNat := by omega
    rw [outsideMiddle pre d prior tail sizes outside j miss,← mapping]
    by_cases live : visible j = true
    · have no := mt (addWindow out j pre.length d.length nonwrap).mp inPayload
      simp only [observe,live,if_true,same j live (by omega)]
    · simp [observe,live]

/-- Every admitted caller buffer admits the exact decomposition used by the writer
    clauses, including a zero-sized payload or suffix. -/
theorem splitBuffer (xs : List Byte) (start n : Nat) (room : start+n ≤ xs.length) :
    let pre := xs.take start
    let data := (xs.drop start).take n
    let tail := (xs.drop start).drop n
    pre.length=start ∧ data.length=n ∧ pre++data++tail=xs := by
  dsimp only
  refine ⟨by simp [Nat.min_eq_left (by omega : start ≤ xs.length)], ?_, ?_⟩
  · simp [Nat.min_eq_left (by omega : n ≤ xs.length-start)]
  · rw [List.append_assoc,List.take_append_drop,List.take_append_drop]

theorem sealInput (out : Word) (pre d tail : List Byte) (outside unseen : Mem)
    (visible : Word → Bool) (m : Heap) (nonwrap : out.toNat+pre.length+d.length ≤ 2^64)
    (mapping : observe out visible unseen m = view (pre++d++tail) outside)
    (loan : ∀ j : Word, pre.length ≤ j.toNat → j.toNat < pre.length+d.length → visible j = true) :
    ∀ i < d.length, m ((out.toNat:Int)+pre.length+i) = atByte d i := by
  intro i hi
  let j := BitVec.ofNat 64 (pre.length+i)
  have ix : j.toNat = pre.length+i := Nat.mod_eq_of_lt (by omega)
  have k : (out+j).toNat=out.toNat+pre.length+i := by
    rw [BitVec.toNat_add_of_lt (by omega),ix];omega
  have eq := congrFun mapping j
  simp only [observe,loan j (by omega) (by omega),if_true,view,List.length_append,
    if_pos (show j.toNat < pre.length+d.length+tail.length by omega)] at eq
  rw [middleAt pre d tail j.toNat (by omega) (by omega),k,ix] at eq
  simpa only [Nat.add_sub_cancel_left,Int.natCast_add] using eq

/-- Turn the ABI of a read-only call into the exact caller view at the next BL. -/
theorem sealCrcEffect (out : Word) (pre d tail : List Byte) (outside unseen : Mem)
    (visible : Word → Bool) (orig final : Heap) (check : Word) (nonwrap : out.toNat+pre.length+d.length ≤ 2^64)
    (mapping : observe out visible unseen orig = view (pre++d++tail) outside)
    (loan : ∀ j : Word, pre.length ≤ j.toNat → j.toNat < pre.length+d.length → visible j = true)
    (result : check = crc (readInput ((out.toNat:Int)+pre.length) d.length orig))
    (frame : ∀ j, visible j=true → final ((out+j).toNat:Int) = orig ((out+j).toNat:Int)) :
    (check,observe out visible unseen final) = (crc d,view (pre++d++tail) outside) := by
  rw [result,sourceBytes _ _ d (sealInput out pre d tail outside unseen visible orig nonwrap mapping loan),
    readOnlyView _ _ _ _ _ frame,mapping]

theorem copyCrcEffect (out : Word) (src : Int) (pre prior d tail : List Byte) (outside unseen : Mem)
    (visible : Word → Bool) (orig final : Heap) (check : Word)
    (sizes : prior.length = d.length) (nonwrap : out.toNat + pre.length + d.length ≤ 2^64)
    (mapping : observe out visible unseen orig = view (pre++prior++tail) outside)
    (loan : ∀ j : Word, pre.length ≤ j.toNat → j.toNat < pre.length+d.length → visible j = true)
    (input : ∀ i < d.length, orig (src+i) = atByte d i)
    (result : check = crc (readInput src d.length orig))
    (copied : ∀ i : Int, 0 ≤ i → i < d.length → final (out.toNat+pre.length+i) = orig (src+i))
    (retained : ∀ j : Word, visible j = true →
      ((out+j).toNat < out.toNat+pre.length ∨ out.toNat+pre.length+d.length ≤ (out+j).toNat) →
        final ((out+j).toNat:Int) = orig ((out+j).toNat:Int)) :
    (check,observe out visible unseen final) = (crc d,view (pre++d++tail) outside) := by
  rw [result,sourceBytes _ _ d input,copyView out src pre prior d tail outside unseen visible orig final sizes nonwrap mapping loan input copied retained]
end Norito.Release.FrameSuccess
