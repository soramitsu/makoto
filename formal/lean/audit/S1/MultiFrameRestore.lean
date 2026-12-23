import MultiFrameProbe
import FrameLoopRestore

/-! A grant may replace either mutable slice by any equal-length result.
Use all ones on zero arrays to expose every cell in the moving ranges,
including cells that this particular helper would have left untouched. -/
namespace Makoto.S1.MultiFrame
open Projection
open Forest (size)
open Multi (Cell)
open FrameLoop (changed reply reply_ok hit)

variable {q : Shape} {k m : Nat}

def base (q : Shape) (k m : Nat) := q.l + ((k-1)+(m-1))

def answers (q : Shape) (k m : Nat) : List Cell :=
  let left : Cell := {bytes := changed q.n0 (base q k m) q.a q.b}
  let right : Cell := {bytes := changed q.n2 (base q k m) q.e q.f}
  [{bytes := reply q.a q.b},{bytes := reply q.e q.f},left,right,left,right]

def trial (q : Shape) (k m : Nat) := args q k m (answers q k m)

theorem trial_ranges (bound : q.Bounded) (fit : q.call.Fits q.sizes (base q k m)) :
    Holds (trial q k m) (cursor.ranges 21 q.call) := by
  obtain ⟨a,b,c⟩ := fit
  obtain ⟨na,nb,nc,_⟩ := bound.2.2.2.2.2.1
  have valid {arg : Forest.Arg} {r u : Nat} (root : arg.root < 3)
      (ok : arg.Fits q.sizes (base q k m)) (len : ((trial q k m).lists r).length = size q.sizes arg.root)
      (lay : Multi.Fills (trial q k m) u (arg.probe (base q k m))) :
      Holds (trial q k m) (arg.facts 21 r u) := by
    have := Forest.array_size_bound (ns := q.sizes) bound.1 root
    simp only [Forest.Arg.probe,Multi.fills_cons,Multi.Cell.read,Multi.scalar] at lay
    obtain ⟨⟨x,_⟩,⟨y,_⟩,⟨z,_⟩,⟨w,_⟩,_⟩ := lay
    rw [Forest.arg_iff,x,y,show (trial q k m).ints (u+2) = _ from z,
      show (trial q k m).ints (u+3) = _ from w,len,show (trial q k m).ints 21 = ↑(base q k m) from rfl]
    unfold Word
    unfold Forest.Arg.Fits at ok
    omega
  have slots := args_lay q k m (answers q k m)
  simp only [Forest.Call.probe,Multi.fills_append] at slots
  obtain ⟨⟨⟨_,p⟩,m⟩,t⟩ := slots
  rw [Forest.Cursor.ranges,holds_append,holds_append]
  exact ⟨⟨valid na.1 a List.length_replicate p,valid nb.1 b List.length_replicate m⟩,
    valid nc.1 c List.length_replicate t⟩

theorem trial_restore (bound : q.Bounded) (fit : q.call.Fits q.sizes (base q k m)) :
    Holds (trial q k m) (cursor.restore q.call) := by
  have first := reply_ok (n := q.n0) (k := base q k m) (l := q.a) (h := q.b)
    (bound.1 _ (by simp [Shape.sizes])) fit.1
  have last := reply_ok (n := q.n2) (k := base q k m) (l := q.e) (h := q.f)
    (bound.1 _ (by simp [Shape.sizes])) fit.2.2
  simp only [Forest.Cursor.restore,holds_cons,holds_nil,and_true,slice_iff]
  exact ⟨first.1,first.2.1,last.1,last.2.1,first.2.2,last.2.2,rfl,rfl⟩

theorem trial_back (bound : q.Bounded) (room : q.Room) (sums : Valid q.sums)
    (pos : 0 < k) (le : k ≤ q.u) (pos' : 0 < m) (le' : m ≤ q.v)
    (fit : q.call.Fits q.sizes (base q k m)) : Holds (trial q k m) q.back := by
  have grant : Holds (trial q k m) (cursor.grant 3) :=
    Forest.granted (ρ := trial q k m) (s := cursor) (n := 3) rfl rfl
  obtain ⟨init,unpack⟩ := holds_append.mp grant
  have on : (trial q k m).options (cursor.base+1) ≠ none := by change some (0 : Int) ≠ none; decide
  rw [Shape.back,holds_append,Forest.after_iff]
  exact ⟨probe_body bound room sums pos le pos' le',⟨(holds_append.mp init).1,
    fun _ => holds_append.mpr ⟨holds_append.mpr ⟨unpack,trial_ranges bound fit⟩,
    trial_restore bound fit⟩⟩,⟨fun _ => rfl,fun h => False.elim (on h)⟩,
    fun _ => rfl,fun h => False.elim (on h)⟩

theorem trial_off (room : q.Room) (fit : q.call.Fits q.sizes (base q k m))
    (left : (inv 41 0 q.left).eval (trial q k m) 0)
    (right : (inv 42 2 q.right).eval (trial q k m) 0) :
    let j := (k-1)+(m-1)
    (q.left < j + q.a ∨ j + q.b ≤ q.left) ∧ (q.right < j + q.e ∨ j + q.f ≤ q.right) := by
  change (read 41 q.left).eval _ _ = (read 0 q.left).eval _ _ at left
  change (read 42 q.right).eval _ _ = (read 2 q.right).eval _ _ at right
  have x := left.trans (old_left room.1)
  have y := right.trans (old_right room.2)
  let j := (k-1)+(m-1)
  change Makoto.Seq.get (changed q.n0 (q.l+j) q.a q.b) (↑q.l + ↑q.left) = 0 at x
  change Makoto.Seq.get (changed q.n2 (q.l+j) q.e q.f) (↑q.l + ↑q.right) = 0 at y
  constructor
  · apply Decidable.byContradiction
    intro bad
    change ¬ (q.left < j+q.a ∨ j+q.b ≤ q.left) at bad
    have h := hit (n := q.n0) (k := q.l+j) (l := q.a) (h := q.b) (o := q.left-j)
      fit.1 (by omega) (by omega)
    rw [show ((q.l : Int) + q.left) = ↑(q.l+j+(q.left-j) : Nat) by omega,h] at x
    contradiction
  apply Decidable.byContradiction
  intro bad
  change ¬ (q.right < j+q.e ∨ j+q.f ≤ q.right) at bad
  have h := hit (n := q.n2) (k := q.l+j) (l := q.e) (h := q.f) (o := q.right-j)
    fit.2.2 (by omega) (by omega)
  rw [show ((q.l : Int) + q.right) = ↑(q.l+j+(q.right-j) : Nat) by omega,h] at y
  contradiction

theorem apart_of_all (live : q.Live) (fit : q.call.Fits q.sizes (q.l + q.span))
    (ok : ∀ k m, 0 < k → k ≤ q.u → 0 < m → m ≤ q.v →
      let j := (k-1)+(m-1)
      (q.left < j + q.a ∨ j + q.b ≤ q.left) ∧ (q.right < j + q.e ∨ j + q.f ≤ q.right)) :
    q.Apart := by
  have at_sum (j : Nat) (le : j ≤ q.span) :
      (q.left < j + q.a ∨ j + q.b ≤ q.left) ∧ (q.right < j + q.e ∨ j + q.f ≤ q.right) := by
    obtain ⟨u,v⟩ := live
    unfold Shape.span at le
    let k := min j (q.u-1)
    have h := ok (k+1) (j-k+1) (by omega) (by omega) (by omega) (by omega)
    dsimp only at h
    omega
  have l := (at_sum (min q.span (q.left-q.a)) (by omega)).1
  have r := (at_sum (min q.span (q.right-q.e)) (by omega)).2
  have a : q.a < q.b := fit.1.1
  have c : q.e < q.f := fit.2.2.1
  unfold Shape.Apart
  omega

end Makoto.S1.MultiFrame
