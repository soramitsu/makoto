import FrameLoopProbe

/-! For necessity the helper may return any bytes of the agreed length.
Use all ones on both mutable slices of all-zero cut arrays. Overlap at
any cell, including one away from the first position, becomes observable. -/
namespace Makoto.S1.FrameLoop
open Projection
open Forest (size)
open Multi (Cell zeros)

def reply (l h : Nat) := List.replicate (h-l) (1 : Int)

def changed (n k l h : Nat) :=
  V2.list_splice (zeros n) (k+l : Nat) (k+h : Nat) (reply l h)

variable {n k l h o : Nat} {q : Shape}

theorem reply_ok (small : n ≤ 65535) (fit : l < h ∧ k+h ≤ n) :
    Slice (reply l h) ∧
    Makoto.Seq.len (reply l h) = Makoto.Seq.len (V2.list_slice (zeros n) (k+l : Nat) (k+h : Nat)) ∧
    Makoto.Seq.len (reply l h) = (↑(k+h : Nat) : Int) - ↑(k+l : Nat) := by
  refine ⟨⟨?_,(uniform (h-l) (x := 1) (by unfold Word; decide)).2⟩,?_,?_⟩
  · rw [reply,List.length_replicate]
    exact Multi.fit (by omega)
  · simp [reply,V2.list_slice,zeros,Makoto.Seq.len]
    omega
  simp [reply,Makoto.Seq.len]
  omega

theorem hit (fit : l < h ∧ k+h ≤ n) (lo : l ≤ o) (hi : o < h) :
    Makoto.Seq.get (changed n k l h) (k+o : Nat) = 1 := by
  have len : ((zeros n).take (k+l)).length = k+l := by simp [zeros]; omega
  simp only [changed,V2.list_splice,Makoto.Seq.get,Int.natCast_nonneg,if_true,
    Int.toNat_natCast,List.getD_eq_getElem?_getD,List.append_assoc]
  rw [List.getElem?_append_right (by omega),len,
    List.getElem?_append_left (by simp [reply]; omega)]
  simp [reply,show k+o-(k+l) < h-l by omega]

def answers (q : Shape) : List Cell :=
  let left : Cell := {bytes := changed q.n0 q.l q.a q.b}
  let right : Cell := {bytes := changed q.n2 q.l q.e q.f}
  [{bytes := reply q.a q.b},{bytes := reply q.e q.f},left,right,left,right]

def trial (q : Shape) := args q (answers q)

theorem trial_ranges (bound : q.Bounded) (fit : q.call.Fits q.sizes q.l) :
    Holds (trial q) (cursor.ranges 3 q.call) := by
  obtain ⟨a,b,c⟩ := fit
  obtain ⟨na,nb,nc,_⟩ := bound.2.2.2.2.1
  have valid {arg : Forest.Arg} {r u : Nat} (root : arg.root < 3)
      (ok : arg.Fits q.sizes q.l) (len : ((trial q).lists r).length = size q.sizes arg.root)
      (lay : Multi.Fills (trial q) u (arg.probe q.l)) :
      Holds (trial q) (arg.facts 3 r u) := by
    have := Forest.array_size_bound (ns := q.sizes) bound.1 root
    simp only [Forest.Arg.probe,Multi.fills_cons,Multi.Cell.read,Multi.scalar] at lay
    obtain ⟨⟨x,_⟩,⟨y,_⟩,⟨z,_⟩,⟨w,_⟩,_⟩ := lay
    rw [Forest.arg_iff,x,y,show (trial q).ints (u+2) = _ from z,
      show (trial q).ints (u+3) = _ from w,len,show (trial q).ints 3 = ↑q.l from rfl]
    unfold Word
    unfold Forest.Arg.Fits at ok
    omega
  have slots := args_lay q (answers q)
  simp only [Forest.Call.probe,Multi.fills_append] at slots
  obtain ⟨⟨⟨_,p⟩,m⟩,t⟩ := slots
  rw [Forest.Cursor.ranges,holds_append,holds_append]
  exact ⟨⟨valid na.1 a List.length_replicate p,valid nb.1 b List.length_replicate m⟩,
    valid nc.1 c List.length_replicate t⟩

theorem trial_restore (bound : q.Bounded) (fit : q.call.Fits q.sizes q.l) :
    Holds (trial q) (cursor.restore q.call) := by
  have first := reply_ok (n := q.n0) (k := q.l) (l := q.a) (h := q.b)
    (bound.1 _ (by simp [Shape.sizes])) fit.1
  have last := reply_ok (n := q.n2) (k := q.l) (l := q.e) (h := q.f)
    (bound.1 _ (by simp [Shape.sizes])) fit.2.2
  simp only [Forest.Cursor.restore,holds_cons,holds_nil,and_true,slice_iff]
  exact ⟨first.1,first.2.1,last.1,last.2.1,first.2.2,last.2.2,rfl,rfl⟩

theorem trial_back (bound : q.Bounded) (room : q.l + q.offset < size q.sizes q.root)
    (cap : 0 < q.cap) (fit : q.call.Fits q.sizes q.l) : Holds (trial q) q.back := by
  have grant : Holds (trial q) (cursor.grant 3) :=
    Forest.granted (ρ := trial q) (s := cursor) (n := 3) rfl rfl
  obtain ⟨init,unpack⟩ := holds_append.mp grant
  have on : (trial q).options (cursor.base+1) ≠ none := by change some (0 : Int) ≠ none; decide
  rw [Shape.back,holds_append,Forest.after_iff]
  exact ⟨probe_body bound room cap,⟨(holds_append.mp init).1,
    fun _ => holds_append.mpr ⟨holds_append.mpr ⟨unpack,trial_ranges bound fit⟩,
    trial_restore bound fit⟩⟩,⟨fun _ => rfl,fun h => False.elim (on h)⟩,
    fun _ => rfl,fun h => False.elim (on h)⟩

theorem trial_off (room : q.l + q.offset < size q.sizes q.root)
    (fit : q.call.Fits q.sizes q.l) (ok : (q.inv q.result).eval (trial q) 0) : q.Off := by
  have zero : (q.read q.root).eval (trial q) 0 = 0 := load_old room
  change (q.read q.result).eval (trial q) 0 = (q.read q.root).eval (trial q) 0 at ok
  rw [zero] at ok
  change Makoto.Seq.get ((trial q).lists q.result) ((↑q.l : Int) + ↑q.offset) = 0 at ok
  rw [← Int.natCast_add] at ok
  unfold Shape.Off Shape.range
  unfold Shape.result Shape.root at ok
  split
  · rename_i flag
    rw [if_pos flag] at ok
    change q.offset < q.e ∨ q.f ≤ q.offset
    by_cases lo : q.offset < q.e
    · exact .inl lo
    apply Or.inr
    apply Nat.le_of_not_lt; intro hi
    have eq := hit (n := q.n2) (k := q.l) (l := q.e) (h := q.f) (o := q.offset)
      fit.2.2 (by omega) (by omega)
    exact (by decide : (1 : Int) ≠ 0) (eq.symm.trans ok)
  rename_i flag
  rw [if_neg flag] at ok
  change q.offset < q.a ∨ q.b ≤ q.offset
  by_cases lo : q.offset < q.a
  · exact .inl lo
  apply Or.inr
  apply Nat.le_of_not_lt; intro hi
  have eq := hit (n := q.n0) (k := q.l) (l := q.a) (h := q.b) (o := q.offset)
    fit.1 (by omega) (by omega)
  exact (by decide : (1 : Int) ≠ 0) (eq.symm.trans ok)

end Makoto.S1.FrameLoop
