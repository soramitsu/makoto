import CrossSufficient

/-! A valuation executing the selected arm, including the successful box
case. Construct its reply only after deriving the two slice bounds. This
makes the rank test after the join non-vacuous, even for a zero step. -/
namespace Makoto.S1.Cross
open Projection

variable {b : Block} {q : Shape} {k i : Nat} {xs : List Int}

def Block.probe (b : Block) (q : Shape) (k : Nat) (xs : List Int) : Env :=
  let a := b.offset q.boxed
  let input := List.replicate q.n (0 : Int)
  let out := List.replicate q.first (0 : Int)
  let locals : List Int := [k + (q.first : Int), k, k + (q.first : Int),
    k + (q.gap : Int), k + (q.gap : Int), q.hi]
  { ints := fun i => if i < b.base then xs[i]?.getD 0 else
      if i < a then 0 else locals[i-a]?.getD 0
    lists := fun i => if i < a+6 then input else if i = a+6 then out else
      V2.list_splice input k (↑k + ↑q.first) out
    flags := fun _ => true
    options := fun _ => some 0 }

theorem Block.probe_array (lt : i < b.base) :
    Array q.n ((b.probe q k xs).lists i) := by
  have short : i < b.offset q.boxed + 6 := by unfold offset; omega
  simp only [probe,if_pos short]
  exact ⟨List.length_replicate,zero_bytes _⟩

theorem Block.probe_slots :
    Slots (b.probe q k xs) q (b.offset q.boxed) k := by
  cases h : q.boxed <;> simp +arith [Slots,probe,h,offset,Nat.add_assoc]

theorem Block.probe_reply (root : b.root < b.base) (small : q.first < 2^64)
    (room : q.Room k) :
    Holds (b.probe q k xs) (restored b.root (b.offset q.boxed)) := by
  let ρ := b.probe q k xs
  let a := b.offset q.boxed
  have orig : ρ.lists b.root = List.replicate q.n 0 := by
    have lr : b.root < a+6 := by unfold a offset; omega
    unfold a at lr
    simp only [ρ,probe,if_pos lr]
  have out : ρ.lists (a+6) = List.replicate q.first 0 := by simp [ρ,probe,a]
  obtain ⟨_,lo,hi,_⟩ := (show Slots ρ q a k from probe_slots)
  change Holds ρ (restored b.root a)
  simp only [restored,holds_cons,holds_nil,and_true,slice_iff,part,E.eval,Makoto.Seq.len]
  simp only [Nat.add_assoc,Nat.reduceAdd,lo,hi,out,orig]
  refine ⟨⟨?_,zero_bytes _⟩,?_,?_,?_⟩
  · rw [List.length_replicate]; unfold Word; omega
  · unfold Shape.Room at room
    change (_ : Int) = _
    simp only [V2.list_slice,List.length_take,List.length_drop,List.length_replicate]
    omega
  · change (_ : Int) = _
    rw [List.length_replicate]; omega
  · simp [ρ,probe,a]

theorem Block.reach (bound : q.Bounded) (valid : Valid (b.rows q))
    (root : b.root < b.base) (facts : Holds (b.probe q k xs) b.facts)
    (index : (b.probe q k xs).ints b.index = k)
    (byte : (b.probe q k xs).ints 2 = 0) :
    q.Room k ∧ Holds (b.probe q k xs) (b.after q) := by
  let ρ := b.probe q k xs
  have granted : Holds ρ (alloc b.base) := by
    change ρ.ints 2 = 0 at byte
    simp only [alloc,holds_cons,holds_nil,and_true,E.eval,byte]
    simp [ρ,probe,word,E.eval] <;> grind
  have unpacked : q.boxed = true → Holds ρ (unpack b.base) := by
    intro box
    simp +arith [unpack,holds_cons,holds_nil,ρ,probe,offset,box,word,E.eval]
  have start : Holds ρ (b.start q.boxed) := by
    refine holds_append.mpr ⟨facts,?_⟩
    split
    · rename_i box
      exact holds_append.mpr ⟨holds_append.mpr ⟨granted,holds_one.mpr rfl⟩,unpacked box⟩
    · exact holds_nil ρ
  have len : (ρ.lists b.root).length = q.n := (probe_array root).1
  have slots : Slots ρ q (b.offset q.boxed) (ρ.ints b.index) := by
    change ρ.ints b.index = ↑k at index
    rw [index]; exact probe_slots
  obtain ⟨locals,room⟩ := necessary bound.2.2.2.2.1 valid start len
    (by rw [show ρ.ints b.index = _ from index]; omega) slots
  rw [show ρ.ints b.index = _ from index] at room
  have back := holds_append.mpr ⟨locals,probe_reply root bound.2.2.1 room⟩
  refine ⟨room,?_⟩
  unfold after
  split
  · rename_i box
    refine holds_append.mpr ⟨granted,join_iff.mpr ⟨Or.inl rfl,
      fun _ => ⟨holds_append.mpr ⟨unpacked box,back⟩,?_⟩,fun no => ?_⟩⟩
    · simp [probe]
    · exact False.elim ((by decide : true ≠ false) no)
  · exact back

end Makoto.S1.Cross
