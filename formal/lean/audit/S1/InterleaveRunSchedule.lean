import InterleaveRunCode
import ForestRun

/-! The index of every scheduled attempt is fixed by the enclosing
loop or by the caller's i. Multiplication does not change the number
of draws. Repeated attempts reuse the same two vacant owning slots. -/
namespace Makoto.S1.Interleave
open Forest (Roots Call Attempts Within effect)

def rounds (visit : Nat → Attempts) : Nat → Attempts
  | 0 => []
  | k+1 => visit k ++ rounds visit k

def Code.attempts (i j scale : Nat) : Code → Nat → Attempts
  | .done,_ => []
  | .call g rest,k => (k,g) :: rest.attempts i j scale k
  | .loop b _ acc body rest,k =>
    rounds (fun u => body.attempts i j scale (indexOf acc k (u*scale))) (seed b i j) ++
      rest.attempts i j scale k

def Code.draws (i j : Nat) : Code → Nat
  | .done => 0
  | .call _ rest => rest.draws i j + 1
  | .loop b _ _ body rest => seed b i j * body.draws i j + rest.draws i j

def Shape.schedule (q : Shape) (i j scale : Nat) := q.code.attempts i j scale i

def Code.Free (s : Frame) : Nat → Code → Prop
  | _,.done => True
  | dst,.call _ more => (s dst = none ∧ s (dst+1) = none) ∧ Free s (dst+14) more
  | dst,.loop _ _ acc body more => Free s (dst+4+acc.toNat) body ∧ Free s (dst+4+acc.toNat+body.slots) more

variable {s t : Frame} {dst i j scale k limit r cursor : Nat} {x : Int} {c : Code}
  {q : Shape} {a : Roots} {oracle : Heap.Oracle} {f : Nat → Attempts} {u : Nat × Call}

theorem Code.Free.of_empty (free : ∀ d, dst ≤ d → s d = none) : Free s dst c := by
  induction c generalizing dst with
  | done => trivial
  | call g more ih => exact ⟨⟨free _ (by omega),free _ (by omega)⟩,ih fun _ _ => free _ (by omega)⟩
  | loop _ _ _ _ _ a b => exact ⟨a fun _ _ => free _ (by omega),b fun _ _ => free _ (by omega)⟩

theorem Code.Free.keep (ok : Free s dst c)
    (stable : ∀ d, dst ≤ d → d < dst+c.slots → t d = s d) : Free t dst c := by
  induction c generalizing dst with
  | done => trivial
  | call _ _ ih =>
    rw [Code.slots] at stable
    rw [Free] at ok ⊢
    exact ⟨⟨(stable _ (by omega) (by omega)).trans ok.1.1,
      (stable _ (by omega) (by omega)).trans ok.1.2⟩,
      ih ok.2 (fun _ _ _ => stable _ (by omega) (by omega))⟩
  | loop _ _ _ _ _ a b =>
    rw [Code.slots] at stable
    rw [Free] at ok ⊢
    exact ⟨a ok.1 (fun _ _ _ => stable _ (by omega) (by omega)),
      b ok.2 (fun _ _ _ => stable _ (by omega) (by omega))⟩

theorem mem_rounds (h : u ∈ rounds f k) : ∃ n < k, u ∈ f n := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [rounds,List.mem_append] at h
    rcases h with hit | later
    · exact ⟨k,by omega,hit⟩
    obtain ⟨n,lt,hit⟩ := ih later
    exact ⟨n,by omega,hit⟩

theorem rounds_length (n : Nat) (eq : ∀ m, (f m).length = n) :
    (rounds f k).length = k*n := by
  induction k with
  | zero => simp [rounds]
  | succ k ih => rw [rounds,List.length_append,eq,ih,Nat.succ_mul,Nat.add_comm]

theorem Code.attempts_length (c : Code) :
    (c.attempts i j scale k).length = c.draws i j := by
  induction c generalizing k with
  | done => rfl
  | call _ _ ih => rw [attempts,draws,List.length_cons,ih]
  | loop _ _ _ body _ a b => rw [attempts,draws,List.length_append,
      rounds_length (body.draws i j) (fun _ => a),b]

theorem Shape.schedule_length : (q.schedule i j scale).length = q.code.draws i j :=
  q.code.attempts_length

theorem seed_mono (b : Bool) (left : i ≤ q.l) (right : j ≤ q.m) :
    seed b i j ≤ seed b q.l q.m := by unfold seed; split <;> assumption

theorem Code.within (pre : i ≤ q.l) (pre' : j ≤ q.m) (mult : scale ≤ q.maxScale)
    (bounded : c.Bounded q.sizes.length) (fit : c.Accept q limit) (le : k ≤ limit) :
    Within q.sizes (c.attempts i j scale k) := by
  induction c generalizing k limit with
  | done => simp [Within,attempts]
  | call g more ih =>
    rw [Bounded] at bounded
    rw [Accept] at fit
    intro u mem
    rw [attempts] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨bounded.1,fits_mono fit.1 le⟩
    exact ih bounded.2 fit.2 le u tail
  | loop b cap acc body rest a h =>
    rw [Bounded] at bounded
    rw [Accept] at fit
    intro u mem
    rw [attempts,List.mem_append] at mem
    rcases mem with hit | later
    · obtain ⟨n,lt,atN⟩ := mem_rounds hit
      have high := Nat.le_trans (seed_mono b pre pre') fit.1
      exact a bounded.2.1 (fit.2.1 (by omega)).2 (index_mono acc le (Nat.mul_le_mul (by omega) mult)) u atN
    exact h bounded.2.2 fit.2.2 le u later

theorem Shape.within (bounded : q.Bounded) (safe : q.Safe)
    (pre : i ≤ q.l) (pre' : j ≤ q.m) (mult : scale ≤ q.maxScale) :
    Within q.sizes (q.schedule i j scale) :=
  Code.within pre pre' mult bounded.2.2.2.2.1 safe pre

theorem Code.attempted (off : c.writes r = false) (mem : u ∈ c.attempts i j scale k) :
    r ≠ u.2.a.root ∧ r ≠ u.2.c.root := by
  induction c generalizing k with
  | done => contradiction
  | call _ _ ih =>
    simp only [writes,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at off
    rw [attempts] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨Ne.symm off.1.1,Ne.symm off.1.2⟩
    exact ih off.2 tail
  | loop _ _ _ _ _ left right =>
    rw [writes,Bool.or_eq_false_iff] at off
    rw [attempts,List.mem_append] at mem
    rcases mem with hit | later
    · obtain ⟨_,_,atN⟩ := mem_rounds hit
      exact left off.1 atN
    exact right off.2 later

theorem Shape.untouched (root : r < q.sizes.length) (off : r ∉ cuts q.sizes.length q.code) :
    effect oracle x (q.schedule i j scale) cursor a r = a r := by
  have free : q.code.writes r = false := by
    cases h : q.code.writes r
    · rfl
    exact False.elim (off (mem_cuts.mpr ⟨root,h⟩))
  have keep : ∀ u ∈ q.schedule i j scale, r ≠ u.2.a.root ∧ r ≠ u.2.c.root :=
    fun _ m => Code.attempted free m
  generalize q.schedule i j scale = ys at *
  induction ys generalizing cursor a with
  | nil => rfl
  | cons pair more ih =>
    obtain ⟨k,g⟩ := pair
    have first := keep _ List.mem_cons_self
    rw [effect,ih (fun u m => keep u (List.mem_cons_of_mem _ m))]
    split
    · rw [Call.changed,if_neg first.1,if_neg first.2]
    rfl

end Makoto.S1.Interleave
