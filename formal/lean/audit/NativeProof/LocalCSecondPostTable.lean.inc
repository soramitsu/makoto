import LocalCSecondPost
import LocalCReuseLookupState

/-!
The second insertion leaves the table ready to be read. Both stored
descriptors denote the live input ranges, including at reused
addresses. The one occupied cell admits the original key and each
other cell remains empty. The visibility of the 48-byte bucket
comes from the original grant.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Visible Memory Byte window Cell)
open LocalCPrepare (Static Command)
open LocalCReuse (Object lookupInput)
open LocalCMove (Public)
open LocalCEntry (Resident All Available x)
open LocalCDecision (data)
open LocalCHash (bucket)
open LocalCInput (Write descriptor)
open LocalCDispatch (occupied vacant)

variable {v : Visible} {z : Memory} {base a b i ptr src dst addr : Nat}
  {c : Command} {xs : List Byte}

theorem resident (stat : Static v z) (obj : Object v z i base ptr src dst xs)
    (pub : Public v addr 24)
    (bytes : window z ⟨addr,(descriptor ptr xs.length).length⟩ =
      (descriptor ptr xs.length).map Cell.byte) : Resident v z addr := by
  have bound : ptr+xs.length ≤ 8208 := by
    by_cases nil : xs = []
    · rw [obj.place.null nil,nil];decide
    · exact (obj.place.range nil).2
  have store : Write z z addr (descriptor ptr xs.length) := ⟨bytes,fun _ _ => rfl⟩
  obtain ⟨live,fields⟩ := store.header (by omega) (by omega)
  refine ⟨pub,live,?_,?_,?_,?_,?_,?_⟩
  · rw [fields];exact obj.limit
  · rw [fields]
  · rw [fields]
    change 864 ≤ ptr ∨ (ptr = 0 ∧ xs.length = 0)
    by_cases nil : xs = []
    · exact .inr ⟨obj.place.null nil,by rw [nil];rfl⟩
    · exact .inl (Nat.le_trans (by decide) (obj.place.range nil).1)
  · rw [fields];change ptr+xs.length < 2^64;omega
  · rw [fields];exact stat.pub bound
  · rw [fields];exact obj.bytes

theorem Post.residents (h : Post v z base a b c) (pub : Public v 8208 48) :
    Resident v z 8208 ∧ Resident v z 8232 := by
  have stored := h.settled.bytes
  unfold pair at stored
  obtain ⟨left,right⟩ := LocalCDispatch.separate stored
  rw [LocalCInput.width] at right
  have stat := h.settled.counts.stat
  refine ⟨resident stat h.settled.left (fun j hj => pub j (by omega)) left,
    resident stat h.settled.right ?_ right⟩
  intro j hj
  rw [show 8232+j = 8208+(24+j) by omega]
  exact pub _ (by omega)

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected data

theorem Post.populated (h : Post v z base a b c) (pub : Public v 8208 48) :
    All v z ∧ ∀ flag bs, Available z flag bs := by
  have key := (h.residents pub).1
  have rest := fun i pos ne => vacant v (h.otherTable i pos ne) (h.settled.other i pos ne)
  constructor
  · intro j pos
    by_cases eq : j = (bucket c.key).val
    · rw [eq]
      exact occupied key h.settled.words h.settled.ownerWords
    · exact (rest j pos eq).1
  intro flag bs
  have cap : (LocalCEntry.image z (bucket bs).val).cap ≤ 1 := by
    by_cases eq : (bucket bs).val = (bucket c.key).val
    · rw [eq,LocalCEntry.image]
      have head : LocalCCandidate.metadata z (LocalCEntry.cell (bucket c.key).val) =
          ⟨8208,1,1⟩ := h.settled.words.fields
      rw [head]
      exact Nat.le_refl 1
    · rw [(rest _ (bucket bs).isLt eq).2];decide
  intro _ _ large
  exact (Nat.not_lt_of_le (Nat.le_trans cap (by decide)) large).elim

theorem Post.admitted (h : Post v z base a b c) (pub : Public v 8208 48) :
    LocalCLookup.Entry v z x ∧ LocalCLookup.Tail v z x c.insert ∧ LocalCEntry.Fits z c.insert ∧
    x.slot z = (bucket c.key).val ∧ x.info z = ⟨8208,1,1⟩ ∧ data z 8208 = data z 24 := by
  have input := lookupInput h.settled.counts.stat h.flag h.settled.left
  obtain ⟨table,available⟩ := h.populated pub
  obtain ⟨entry,tail,slot,room⟩ := LocalCEntry.established input table (available _ _)
  refine ⟨entry,tail,room,slot,?_,h.ownership.keyBytes.trans input.value.symm⟩
  change LocalCEntry.image z (x.slot z) = _
  rw [slot]
  exact h.settled.words.fields

run_cmd do
  checkNativeProofAxioms ``resident
  checkNativeProofAxioms ``Post.residents
  checkNativeProofAxioms ``Post.populated
  checkNativeProofAxioms ``Post.admitted

end NativeProof.LocalCSecond
