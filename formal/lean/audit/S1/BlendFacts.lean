import BlendGoals
import DispatchSufficient
import SignedSliceRows

/-! Relate the actual Ukehi declarations to the index interval and the
history of branch tests. Equal address expressions on the same version
of an array denote the same byte, even across nested branch entries. -/
namespace Makoto.S1.Blend
open Projection
open Forest (Lengths Cursor Piece)
open Cross (Vars Facts)

variable {q : Shape} {ns : List Nat} {s : Cursor} {c : Code} {i d r o t : Nat}
  {ρ : Env} {hist : List Test} {y : Bool}

theorem entry_info (h : Holds ρ q.entry) :
    let n := q.sizes.length
    Lengths ρ q.sizes id ∧ ↑q.low ≤ ρ.ints n ∧ ρ.ints n ≤ ↑q.l ∧
      ρ.ints (n+2) ≤ ↑q.m ∧ q.Input (fun f => ρ.ints (n+3+f)) := by
  simp only [Shape.entry,holds_append,Forest.arrays_iff,holds_cons,holds_nil,and_true,
    Cross.less,E.eval] at h
  obtain ⟨⟨⟨⟨arr,_⟩,types⟩,low,hi,hi'⟩,bounds⟩ := h
  refine ⟨?_,low,hi,hi',?_⟩
  · intro j hj
    simpa only [Nat.zero_add,id] using (arr j hj).1
  intro f hf
  have mem := List.mem_range.mpr hf
  have word := SignedSlice.signed_iff.mp (types _ (List.mem_map_of_mem mem))
  have lim : Holds ρ (SignedSlice.bounds (q.factor f) (q.sizes.length+3+f)) :=
    fun x hx => bounds x (List.mem_flatMap.mpr ⟨f,mem,hx⟩)
  simp only [SignedSlice.bounds,holds_cons,holds_nil,and_true,E.eval,SignedSlice.eval_literal] at lim
  exact ⟨word,lim⟩

theorem Code.lengths (pre : Lengths ρ ns s.root)
    (h : Holds ρ (c.gen ns i d s).facts) :
    Lengths ρ ns (c.gen ns i d s).next.root := by
  induction c generalizing s d with
  | done => exact pre
  | call g more ih =>
    obtain ⟨here,rest⟩ := holds_append.mp h
    exact ih (Forest.after_lengths pre here) rest
  | loop b v f body more _ ih =>
    obtain ⟨here,rest⟩ := holds_append.mp h
    exact ih (Dispatch.Cut.lengths pre here) rest
  | branch r o t y z more left right tail =>
    obtain ⟨_,fork⟩ := holds_append.mp h
    obtain ⟨join,rest⟩ := holds_append.mp fork
    apply tail _ rest
    apply Forest.join_lengths _ _ join
    · exact fun ys => left pre ys
    · exact fun zs => right pre zs

def byte (ρ : Env) (rs : Nat → Nat) (i r o : Nat) :=
  Makoto.Seq.get (ρ.lists (rs r)) (ρ.ints i + ↑o)

def Known (ρ : Env) (rs : Nat → Nat) (i : Nat) (hist : List Test) :=
  ∀ p ∈ hist, decide (byte ρ rs i p.r p.o < p.t) = p.side

theorem known_nil {rs : Nat → Nat} : Known ρ rs i [] := by simp [Known]

theorem Known.after {rs next : Nat → Nat} {writes : Nat → Bool}
    (pre : Known ρ rs i hist) (off : ∀ j, writes j = false → next j = rs j) :
    Known ρ next i (retain hist writes) := by
  intro p hp
  obtain ⟨mem,skip⟩ := List.mem_filter.mp hp
  simpa only [byte,off p.r (by simpa using skip)] using pre p mem

theorem step_root {g : Forest.Call}
    (off : (g.a.root == r || g.c.root == r) = false) :
    (s.step g).root r = s.root r := by
  simp only [Bool.or_eq_false_iff,beq_eq_false_iff_ne] at off
  simp [Cursor.step,Ne.symm off.1,Ne.symm off.2]

theorem Code.stable (off : c.writes r = false) :
    (c.gen ns i d s).next.root r = s.root r := by
  induction c generalizing s d with
  | done => rfl
  | call g more ih =>
    rw [writes,Bool.or_eq_false_iff] at off
    exact (ih (s := s.step g) (d := d) off.2).trans (step_root off.1)
  | loop flag v f body more _ ih =>
    rw [writes,Bool.or_eq_false_iff] at off
    simp only [gen,Piece.seq,ih off.2,Cut.outside,Dispatch.Cut.root,mem_cuts,off.1,
      Bool.false_eq_true,and_false,if_false]
  | branch root o t y z more left right tail =>
    simp only [writes,Bool.or_eq_false_iff] at off
    simp only [gen,Piece.seq,tail off.2,Cursor.join,Forest.merge,Forest.modified,
      List.mem_filter,left off.1.1,right off.1.2,Dispatch.load,Cursor.enter,bne_self_eq_false,
      Bool.false_eq_true,and_false,if_false]

theorem observe (prev : Known ρ s.root i hist) (read : Holds ρ (load s i r o).facts)
    (choice : Holds ρ [Multi.guardFact (s.base+3) (s.base+2) t,Cross.test (s.base+3) y]) :
    allows hist r o t y = true ∧ Known ρ s.root i (⟨r,o,t,y⟩::hist) := by
  obtain ⟨adds,g⟩ := holds_append.mp read
  obtain ⟨a,b⟩ := holds_append.mp adds
  have add : ρ.ints s.base = ρ.ints i + ↑o := (Cross.asNum_iff.mp a).1
  have idx : ρ.ints (s.base+1) = ρ.ints s.base := (Cross.asNum_iff.mp b).1
  have val : ρ.ints (s.base+2) = Makoto.Seq.get (ρ.lists (s.root r)) (ρ.ints (s.base+1)) :=
    (holds_cons.mp (holds_cons.mp g).2).1
  simp only [holds_cons,holds_nil,and_true,Multi.guardFact,Cross.test,E.eval] at choice
  have current : decide (byte ρ s.root i r o < t) = y := by
    simp only [val,idx,add] at choice
    exact choice.1.symm.trans choice.2
  refine ⟨allows_of ?_ current,?_⟩
  · intro p hp root off
    simpa only [root,off] using prev p hp
  intro p hp
  rcases List.mem_cons.mp hp with rfl | later
  · exact current
  exact prev p later

end Makoto.S1.Blend
