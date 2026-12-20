import LocalCSecondChoice

/-!
For every current allocation event, identify the live slot or the
matching release after the second operation. Index only the part
of each journal that the counters make current. No assumption about
the contents of a retired slot or old event is needed.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Visible Memory evaluate)
open LocalCPrepare (Command used count)
open LocalCReuse (LiveSlot occupantAt)
open LocalCRegrant (Captured)
open LocalCTest (word)

structure Inventory (v : Visible) (z : Memory) (base grants drops flag : Nat) : Prop where
  bound : drops ≤ grants
  live : word v z 864 8 = some (grants-drops)
  serial : word v z 872 8 = some (base+grants)
  tick : word v z 888 8 = some (grants+drops)
  releases : word v z 6984 8 = some drops
  ids : ∀ id, (∃ i ptr n, LiveSlot v z i ptr n id) ↔ base < id ∧ id ≤ base+(grants-drops)
  events : ∀ i, i < grants → ∃ ptr n, 0 < n ∧ Captured z i (base+i) ptr n ∧
    if i < drops then
      Logged z ptr n i (grants+i) (base+i) flag ∧
      (∀ j, j < n → z (ptr+j) = .freed) ∧ evaluate z (.release ptr n) = none
    else LiveSlot v z i ptr n (base+i+1)

variable {v : Visible} {m z : Memory} {base a b : Nat} {c : Command}

theorem emptyIDs (live : word v z 864 8 = some 0) (base n : Nat) (id : Nat) :
    (∃ i ptr len, LiveSlot v z i ptr len id) ↔ base < id ∧ id ≤ base+(n-n) := by
  constructor
  · rintro ⟨_,_,_,slot⟩
    obtain ⟨_,actual,lt⟩ := slot.present
    rw [Option.some.inj (actual.symm.trans live)] at lt
    omega
  · omega

theorem Post.inventory (h : Post v z base a b c) :
    Inventory v z base (count c.key c.val+1) 0 c.insert := by
  have s := h.settled
  refine ⟨Nat.zero_le _,s.counts.live,?_,s.counts.tick,h.drops,?_,?_⟩
  · rw [← Nat.add_assoc]
    exact s.counts.serial
  · simpa only [Nat.sub_zero,Nat.add_assoc] using h.ownership.interval
  intro i hi
  by_cases last : i = count c.key c.val
  · subst i
    exact ⟨8208,48,by decide,s.recorded,by rw [if_neg (Nat.not_lt_zero _)];exact s.bucketSlot⟩
  obtain ⟨p,xs,_,atSlot⟩ := occupantAt (a := a) (b := b) (key := c.key) (val := c.val)
    (i := i) (by omega)
  obtain ⟨slot,_,len⟩ := s.inputSlot atSlot
  refine ⟨p,xs.length,len,?_,by rw [if_neg (Nat.not_lt_zero _)];exact slot⟩
  rcases atSlot with ⟨ne,hi,hp,hx,_⟩ | ⟨ne,hi,hp,hx,_⟩
  all_goals subst i p xs
  · exact (s.left.active ne).captured
  · have eq : used base c.key = base + used 0 c.key := by unfold used;split <;> omega
    rw [← eq]
    exact (s.right.active ne).captured

theorem Failed.inventory (h : Failed v z base a b c) :
    Inventory v z base (count c.key c.val) (count c.key c.val) 1 := by
  refine ⟨Nat.le_refl _,by rw [Nat.sub_self];exact h.live,h.serial,h.tick,h.drops,
    emptyIDs h.live _ _,?_⟩
  intro i hi
  obtain ⟨p,xs,_,atSlot⟩ := occupantAt (a := a) (b := b) hi
  simp only [if_pos hi]
  rcases atSlot with ⟨ne,idx,_,_,_⟩ | ⟨ne,idx,_,_,_⟩
  · subst i
    obtain ⟨grant,gone⟩ := h.keyGone ne
    have len := List.length_pos_iff.mpr ne
    exact ⟨a,_,len,grant,gone.1,gone.2,(gone.inaccessible len).2⟩
  · subst i
    obtain ⟨grant,gone⟩ := h.valGone ne
    have len := List.length_pos_iff.mpr ne
    have eq : used base c.key = base + used 0 c.key := by unfold used;split <;> omega
    rw [eq] at grant
    exact ⟨b,_,len,grant,gone.1,gone.2,(gone.inaccessible len).2⟩

theorem Remove.Result.inventory {key : List LocalCFrame.Byte} (h : Remove.Result v m z base a key) :
    Inventory v z base (used 0 key) (used 0 key) 0 := by
  refine ⟨Nat.le_refl _,by rw [Nat.sub_self];exact h.live,h.serial,?_,h.drops,
    emptyIDs h.live _ _,?_⟩
  · rw [← Nat.two_mul]
    exact h.tick
  intro i hi
  have ne : key ≠ [] := by intro nil;simp [nil,used] at hi
  simp only [if_pos hi]
  simp only [used,if_neg ne] at hi ⊢
  have eq : i = 0 := by omega
  subst i
  exact ⟨a,_,List.length_pos_iff.mpr ne,h.captured ne,h.gone ne⟩

def grants (c : Command) :=
  if c.insert = 0 then used 0 c.key
  else if c.refused = 1 then count c.key c.val else count c.key c.val + 1

def releases (c : Command) :=
  if c.insert = 0 then used 0 c.key
  else if c.refused = 1 then count c.key c.val else 0

theorem inventory (done : result v base a b c m z) (flag : c.insert ≤ 1) :
    Inventory v z base (grants c) (releases c) c.insert := by
  by_cases remove : c.insert = 0
  · simp only [result,grants,releases,remove,if_true] at done ⊢
    exact done.inventory
  by_cases fail : c.refused = 1
  · simp only [result,grants,releases,if_neg remove,if_pos fail] at done ⊢
    rw [show c.insert = 1 by omega]
    exact done.inventory
  simp only [result,grants,releases,if_neg remove,if_neg fail] at done ⊢
  exact done.inventory

run_cmd do
  checkNativeProofAxioms ``emptyIDs
  checkNativeProofAxioms ``Post.inventory
  checkNativeProofAxioms ``Failed.inventory
  checkNativeProofAxioms ``Remove.Result.inventory
  checkNativeProofAxioms ``inventory

end NativeProof.LocalCSecond
