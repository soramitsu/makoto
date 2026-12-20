import LocalCGrantCarry

/-!
The grant advances the registry and records one new event. The writes
to the selected table cell and owner, and resetting inside, do not
change the live input objects, the allocation evidence or the six
earlier lookup results. The row and drop counter are carried unchanged
without assigning them any assumed value.
-/
namespace NativeProof.LocalCAppend
open LocalCFrame (Memory Visible Byte)
open LocalCPrepare (Counts count Same Mapped Object address used heap block event
  Untouched Answer)
open LocalCTest (word)
open LocalCGrant (Success)

attribute [local irreducible] LocalCImages.scalar LocalCDecision.data

structure Persistent (v : Visible) (t : Memory) (key val : List Byte) (r : Nat) : Prop where
  counts : Counts v t (count key val + 1)
  block : LocalCGrant.Block v t (count key val)
  recorded : LocalCGrant.Recorded t (count key val)
  request : word v t 7032 8 = some 48
  id : word v t 7040 8 = some (count key val + 1)
  left : Object v t 0 24 key
  right : Object v t (used 0 key) 7008 val
  flag : word v t 216 8 = some 1
  keyID : word v t 6992 8 = some (ident 0 key)
  valID : word v t 7000 8 = some (ident (used 0 key) val)
  attempt : word v t 6976 8 = some r
  lookup : Answer v t key 0 1 1

abbrev Stable (u t : Memory) :=
  ∀ j, (j < 64 ∨ (160 ≤ j ∧ j < 256) ∨ (864 ≤ j ∧ j < 880) ∨
    (888 ≤ j ∧ j < 8208)) → t j = u j

variable {v : Visible} {m u t : Memory} {key val bs : List Byte} {a n i r : Nat}

theorem stableObject (same : Stable u t) (idx : i < 2) (loc : a = 24 ∨ a = 7008)
    (obj : Object v u i a bs) : Object v t i a bs := by
  have hdr : Same u t a 24 := fun _ _ => same _ (by omega)
  have payload : LocalCHash.Same u t (address i bs) bs.length := by
    intro j hj
    have bound := obj.limit
    have pos : bs ≠ [] := by intro nil; simp [nil] at hj
    apply same
    rw [address,if_neg pos]
    unfold heap
    omega
  have eq := LocalCEntry.sameFields hdr
  refine ⟨hdr.live obj.live,eq.trans obj.fields,payload.readable obj.bytes,?_,
    obj.limit,fun pos => (obj.reg pos).keep ?_⟩
  · refine Eq.trans ?_ obj.value
    unfold LocalCDecision.data
    rw [eq,obj.fields,payload.image]
  · intro j hj
    apply same
    unfold block
    omega

theorem stableRange (call : Call v m key val r)
    (success : Success v m u (count key val)) (same : Stable u t)
    (loc : a+n ≤ 64 ∨ (160 ≤ a ∧ a+n ≤ 256) ∨ (6960 ≤ a ∧ a+n ≤ 7032)) :
    Same m t a n := by
  have idx := call.args.bound
  intro j hj
  rw [same _ (by omega)]
  apply success.frame
  · unfold Untouched block event
    omega
  all_goals omega

theorem persistCounters (call : Call v m key val r)
    (success : Success v m u (count key val)) (same : Stable u t) :
    word v t 6960 8 = word v m 6960 8 ∧ word v t 6984 8 = word v m 6984 8 :=
  ⟨LocalCHash.Same.wordAt (stableRange call success same (by decide)) v,
    LocalCHash.Same.wordAt (stableRange call success same (by decide)) v⟩

theorem persistHistory (call : Call v m key val r)
    (success : Success v m u (count key val)) (same : Stable u t) (idx : i < count key val) :
    Same m t (block i) 40 ∧ Same m t (event i) 32 := by
  have bound := call.args.bound
  constructor
  all_goals
    intro j hj
    rw [same _ (by simp only [block,event]; omega)]
    apply success.frame <;> simp only [Untouched,block,event] <;> omega

theorem persist (call : Call v m key val r)
    (success : Success v m u (count key val)) (map : Mapped u t)
    (same : Stable u t) : Persistent v t key val r := by
  have idx := call.args.bound
  have post {b n : Nat} (loc : (864 ≤ b ∧ b+n ≤ 880) ∨ (888 ≤ b ∧ b+n ≤ 8208)) :
      Same u t b n := fun _ _ => same _ (by omega)
  have before {b n : Nat}
      (loc : b+n ≤ 64 ∨ (160 ≤ b ∧ b+n ≤ 256) ∨ (6960 ≤ b ∧ b+n ≤ 7032)) :
      Same m t b n := stableRange call success same loc
  obtain ⟨left,right⟩ := LocalCGrant.kept call success
  exact ⟨⟨success.counts.s.after map,(post (by decide)).wordAt success.counts.live,
      (post (by decide)).wordAt success.counts.serial,(post (by decide)).wordAt success.counts.tick⟩,
    success.registered.keep (post (by unfold block; omega)),
    success.recorded.keep (post (by unfold event; omega)),
    (post (by decide)).wordAt success.request,(post (by decide)).wordAt success.id,
    stableObject same (by decide) (by decide) left,
    stableObject same (by unfold used; split <;> decide) (by decide) right,
    (before (by decide)).wordAt call.args.flag,(before (by decide)).wordAt call.args.keyID,
    (before (by decide)).wordAt call.args.valID,(before (by decide)).wordAt call.args.attempt,
    ⟨(before (by decide)).wordAt call.lookup.selected,(before (by decide)).wordAt call.lookup.chain,
      (before (by decide)).wordAt call.lookup.pos,(before (by decide)).wordAt call.lookup.found,
      (before (by decide)).wordAt call.lookup.growth,(before (by decide)).wordAt call.lookup.capacity⟩⟩

run_cmd do
  checkNativeProofAxioms ``stableObject
  checkNativeProofAxioms ``stableRange
  checkNativeProofAxioms ``persistCounters
  checkNativeProofAxioms ``persistHistory
  checkNativeProofAxioms ``persist

end NativeProof.LocalCAppend
