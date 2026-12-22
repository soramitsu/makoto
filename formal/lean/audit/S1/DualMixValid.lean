import DualMixRows
import DualSliceCorners

/-! The common window is nonempty at every allowed input. For necessity
choose one granting allocation, bind all three copies of the checked
endpoints, then use the helper precondition on the first alias pair. -/
namespace Makoto.S1.DualMix
open Projection
open Cross (Vars Facts add asNum_iff required_iff required)
open ArrayCall (valid_append)
open SignedSlice (bind_iff cast_iff)
set_option maxHeartbeats 1800000

variable {q : Shape} {ρ : Env} {r u t j : Nat} {hs : Facts}

def probe (n : Nat) (x i j y k l : Int) : Env :=
  { lists := fun _ => List.replicate n 0
    options := fun _ => some 0
    ints := fun z => match z with
      | 3 => x
      | 5 => i
      | 6 => j
      | 7 => y
      | 8 => k
      | 9 => l
      | 10 => i*j
      | 11 | 14 | 19 | 21 | 23 | 25 | 27 | 29 => x+i*j
      | 12 => k*l
      | 13 | 15 | 20 | 22 | 24 | 26 | 28 | 30 => y+k*l
      | _ => 0 }

theorem bind_arg (valid : Valid (argRows r u t j hs)) (pre : Holds ρ hs)
    (l : ρ.ints u = ρ.ints 14) (h : ρ.ints (u+1) = ρ.ints 15)
    (a : ρ.ints (u+2) = ρ.ints u) (b : ρ.ints (u+3) = ρ.ints (u+1)) :
    Holds ρ (argFacts r u) := by
  simp only [argRows,valid_cons,valid_nil,and_true,Row.valid,row,word_iff,add,E.eval,
    holds_append,asNum_iff,Int.natCast_zero,Int.add_zero,Makoto.Seq.len] at valid
  obtain ⟨first,second,ord,inside⟩ := valid
  have one := And.intro pre (And.intro l (l.symm ▸ first ρ pre : Word 64 (ρ.ints u)))
  have two := And.intro one (And.intro h (h.symm ▸ second ρ one : Word 64 (ρ.ints (u+1))))
  exact arg_iff.mpr ⟨⟨one.2,two.2⟩,⟨a,a.symm ▸ one.2.2⟩,⟨b,b.symm ▸ two.2.2⟩,
    by rw [a,b]; exact ord ρ two,by rw [b]; exact inside ρ two⟩

theorem Shape.necessary (valid : Valid q.goals) : q.Safe := by
  simp only [goals,valid_append,arithmetic_iff] at valid
  obtain ⟨⟨⟨⟨⟨_,⟨mul,low,mul',high,left,right⟩⟩,first⟩,second⟩,third⟩,required⟩ := valid
  refine ⟨rfl,?_⟩
  intro x i j y k l input
  let e := probe q.n x i j y k l
  have root : Projection.Array q.n (List.replicate q.n 0) := ⟨List.length_replicate,zero_bytes _⟩
  have start : Holds e q.entry := entry_iff.mpr
    ⟨DualSlice.entry_iff.mpr ⟨root,input⟩,root,root,by simp [e,probe,Word]⟩
  have p := mul e start
  have m : Holds e q.scaled := holds_append.mpr ⟨start,bind_iff.mpr ⟨rfl,p⟩⟩
  have a := low e m
  have n : Holds e q.low := holds_append.mpr ⟨m,bind_iff.mpr ⟨rfl,a⟩⟩
  have w := mul' e n
  have v : Holds e q.extended := holds_append.mpr ⟨n,bind_iff.mpr ⟨rfl,w⟩⟩
  have b := high e v
  have z : Holds e q.high := holds_append.mpr ⟨v,bind_iff.mpr ⟨rfl,b⟩⟩
  have f := left e z
  have u : Holds e q.first := holds_append.mpr ⟨z,cast_iff.mpr ⟨rfl,f⟩⟩
  have grant : Holds e q.granted := by
    refine holds_append.mpr ⟨holds_append.mpr ⟨u,cast_iff.mpr ⟨rfl,right e u⟩⟩,?_⟩
    simp [cursor,Forest.Cursor.grant,Forest.Cursor.alloc,Cross.unpack,Cross.someTest,
      holds_cons,holds_nil,word,E.eval,e,probe]
  have one := bind_arg first grant rfl rfl rfl rfl
  have two := bind_arg second (holds_append.mpr ⟨grant,one⟩) rfl rfl rfl rfl
  have pair := holds_append.mpr ⟨holds_append.mpr ⟨grant,one⟩,two⟩
  have ready : Holds e q.ready :=
    holds_append.mpr ⟨pair,bind_arg third pair rfl rfl rfl rfl⟩
  have inside := (arg_iff.mp one).2.2.2.2
  have size : (e.lists 0).length = q.n := root.1
  have nonempty : (Cross.required 0 21).eval e 0 :=
    (valid_cons.mp required).1 e ready
  have ord := (required_iff (a := 21) (ρ := e) f.1 inside).mp nonempty
  rw [size] at inside
  exact ⟨p,a,w,b,f.1,ord,inside⟩

def Room (ρ : Env) (r : Nat) :=
  Word 64 (ρ.ints 14) ∧ Word 64 (ρ.ints 15) ∧ ρ.ints 14 < ρ.ints 15 ∧
    ρ.ints 15 ≤ (ρ.lists r).length

theorem Shape.room (ok : q.Safe) (pre : Holds ρ q.granted) : Room ρ 0 ∧ Room ρ 1 ∧ Room ρ 2 := by
  have both := (holds_append.mp pre).1
  obtain ⟨selected,⟨a,b,_⟩⟩ := both_iff.mp both
  have ⟨size,_,lt,bound⟩ := DualSlice.Shape.checked_ends ok selected
  have l := (cast_iff.mp (holds_append.mp (holds_append.mp both).1).2).2
  have h := (cast_iff.mp (holds_append.mp both).2).2
  change (ρ.lists 0).length = q.n at size
  change ρ.ints 15 ≤ (ρ.lists 0).length at bound
  exact ⟨⟨l,h,lt,bound⟩,⟨l,h,lt,by rwa [a.1,← size]⟩,⟨l,h,lt,by rwa [b.1,← size]⟩⟩

theorem arg_valid (ok : ∀ e, Holds e hs → Room e r) : Valid (argRows r u t j hs) := by
  simp only [argRows,valid_cons,valid_nil,and_true,Row.valid,row,word_iff,add,E.eval,
    holds_append,asNum_iff,Int.natCast_zero,Int.add_zero,Makoto.Seq.len]
  refine ⟨fun e h => (ok e h).1,fun e h => (ok e h.1).2.1,?_,?_⟩
  · intro e h
    rw [h.1.2.1,h.2.1]
    exact Int.le_of_lt (ok e h.1.1).2.2.1
  intro e h
  rw [h.2.1]
  exact (ok e h.1.1).2.2.2

theorem precondition (lt : ρ.ints 14 < ρ.ints 15) (facts : Holds ρ (argFacts r u)) :
    (required r (u+2)).eval ρ 0 := by
  have h := arg_iff.mp facts
  apply (required_iff h.2.1.2.1 h.2.2.2.2).mpr
  change ρ.ints (u+2) < ρ.ints (u+3)
  omega

theorem Shape.sufficient (bound : q.Bounded) (ok : q.Safe) : Valid q.goals := by
  simp only [goals,valid_append]
  refine ⟨⟨⟨⟨⟨Chain.helper_valid,arithmetic_ok bound ok⟩,arg_valid (fun _ h => (room ok h).1)⟩,
    arg_valid (fun _ h => (room ok (holds_append.mp h).1).2.1)⟩,
    arg_valid (fun _ h => (room ok (holds_append.mp (holds_append.mp h).1).1).2.2)⟩,?_⟩
  simp only [preconditions,valid_cons,valid_nil,and_true,row,Row.valid,ready,holds_append]
  refine ⟨?_,?_,?_⟩ <;> rintro e ⟨⟨⟨grant,a⟩,b⟩,c⟩ <;> have lt := (room ok grant).1.2.2.1
  · exact precondition lt a
  · exact precondition lt b
  exact precondition lt c

theorem Shape.valid_iff (bound : q.Bounded) : Valid q.goals ↔ q.Safe :=
  ⟨necessary,sufficient bound⟩

theorem Shape.corners_iff (bound : q.Bounded) : Valid q.goals ↔ q.Corners :=
  (valid_iff bound).trans (DualSlice.Shape.corners_iff bound)

end Makoto.S1.DualMix
