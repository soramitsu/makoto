import LocalCCleanupOutcome

/-!
On the first refusal the only recorded drops are inputs. Read the
during_call flag at its own address for the validation pass. Each later
Drop binding comes from a single retained 16-byte read. Its two flags
and identity come from those bytes, including the case where the second
argument was the sole nonempty one.
-/
namespace NativeProof.LocalCReleaseIds
open LocalCFrame (Visible Memory Byte Cell window)
open LocalCMove (Public Readable)
open LocalCPrepare (Static count used)
open LocalCInput (Write)
open LocalCTest (word little)
open LocalCCleanup (Outcome Gone dropBytes)
open LocalCHash (encode octets decoded readEffect)

def slot (j : Nat) := 7048 + 16*j

structure Drop where
  id : Nat
  during : Nat
  payload : Nat

def decode (bs : List Byte) : Drop :=
  ⟨little (bs.take 8),little ((bs.drop 8).take 4),little ((bs.drop 12).take 4)⟩

structure Entry (v : Visible) (m : Memory) (j : Nat) : Prop where
  active : word v m (slot j+8) 4 = some 1
  pub : Public v (slot j) 16
  live : Readable m (slot j) 16
  fields : decode (readEffect m (slot j) 16).reads = ⟨j+1,1,1⟩

structure Journal (v : Visible) (m : Memory) (total : Nat) : Prop where
  drops : word v m 6984 8 = some total
  limit : total ≤ 2
  entries : ∀ j, j < total → Entry v m j

variable {m : Memory} {v : Visible} {j total n : Nat} {key val : List Byte}

theorem entry (s : Static v m) (gone : Gone m total j n) (pos : j < 2)
    (len : n ≤ 8) : Entry v m j := by
  let bs := encode (j+1) ++ octets 4 1 ++ octets 4 1
  have image : window m ⟨slot j,16⟩ = bs.map Cell.byte := by
    simpa only [dropBytes,if_pos len] using gone.1.drop
  have view : Write m m (slot j) bs := ⟨image,fun _ _ => rfl⟩
  have field : window m ⟨slot j+8,4⟩ = (octets 4 1).map Cell.byte := by
    have part : window m ⟨slot j+8,4⟩ = ((window m ⟨slot j,16⟩).drop 8).take 4 := by
      apply List.ext_getElem
      · simp [window]
      · intro i hi _
        simp [window,Nat.add_assoc]
    rw [part,image]
    rfl
  have flag : Write m m (slot j+8) (octets 4 1) := ⟨field,fun _ _ => rfl⟩
  refine ⟨?_,s.pub (by unfold slot; omega),view.live,?_⟩
  · unfold word
    have live : Readable m (slot j+8) 4 := flag.live
    rw [LocalCAggregate.publicBytes (s.pub (by unfold slot; omega)) live]
    change Option.map little (some ((window m ⟨slot j+8,(octets 4 1).length⟩).map
      LocalCFrame.value)) = some 1
    rw [flag.bytes]
    rfl
  · have got : (readEffect m (slot j) 16).reads = bs := view.bytes
    rw [got]
    change Drop.mk (little (encode (j+1))) 1 1 = _
    rw [decoded (by omega)]

theorem journal (s : Static v m) (done : Outcome v m key val)
    (bk : key.length ≤ 8) (bv : val.length ≤ 8) : Journal v m (count key val) := by
  have bound : count key val ≤ 2 := by
    cases key <;> cases val <;> simp [count,used]
  refine ⟨done.drops,bound,?_⟩
  intro i hi
  have pos : i < 2 := by omega
  by_cases first : i < used 0 key
  · have ne : key ≠ [] := by
      intro eq
      simp [used,eq] at first
    have zero : i = 0 := by
      rw [used,if_neg ne] at first
      omega
    subst i
    exact entry s (done.keyGone ne) (by decide) bk
  · rw [count,used] at hi
    have ne : val ≠ [] := by
      intro eq
      rw [if_pos eq] at hi
      exact first hi
    rw [if_neg ne] at hi
    have eq : i = used 0 key := by omega
    subst i
    exact entry s (done.valGone ne) pos bv

run_cmd do
  checkNativeProofAxioms ``entry
  checkNativeProofAxioms ``journal

end NativeProof.LocalCReleaseIds
