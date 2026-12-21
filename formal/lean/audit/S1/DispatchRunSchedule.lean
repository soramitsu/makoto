import DispatchRunCode
import GridRunSchedule

/-! The predicted schedule depends on the current roots, payload,
oracle and cursor. Every loop visit and continuation sees the effects
of all earlier attempts, including those in a selected arm. -/
namespace Makoto.S1.Dispatch
open Forest (Roots Call Attempts Within effect)
open Grid (Visit tour tour_all)

def takeYes (root offset threshold k : Nat) (a : Roots) : Bool :=
  match (a root)[k+offset]? with
  | some (.scalar (.num .u8 y)) => decide (y < threshold)
  | _ => false

def Code.attempts (oracle : Heap.Oracle) (x : Int) (i j : Nat) : Code → Visit
  | .done,_,_,_ => []
  | .call g more,k,cursor,a =>
    (k,g) :: more.attempts oracle x i j k (cursor+1) (if oracle cursor then g.changed k x a else a)
  | .loop b _ body more,k,cursor,a =>
    let xs := tour oracle x (body.attempts oracle x i j) (seed b i j) cursor a
    xs ++ more.attempts oracle x i j k (cursor+xs.length) (effect oracle x xs cursor a)
  | .branch r o t y z more,k,cursor,a =>
    let xs := if takeYes r o t k a then y.attempts oracle x i j k cursor a
      else z.attempts oracle x i j k cursor a
    xs ++ more.attempts oracle x i j k (cursor+xs.length) (effect oracle x xs cursor a)

def Shape.schedule (q : Shape) (oracle : Heap.Oracle) (x : Int) (i j cursor : Nat) (a : Roots) :=
  q.code.attempts oracle x i j i cursor a

def Code.Free (s : Frame) : Nat → Code → Prop
  | _,.done => True
  | dst,.call _ more => (s dst = none ∧ s (dst+1) = none) ∧ Free s (dst+14) more
  | dst,.loop _ _ body more => Free s (dst+3) body ∧ Free s (dst+3+body.slots) more
  | dst,.branch _ _ _ y z more => Free s (dst+4) y ∧ Free s (dst+4+y.slots) z ∧
      Free s (dst+4+y.slots+z.slots) more

variable {s t : Frame} {dst i j k limit r cursor : Nat} {x : Int} {c : Code}
  {q : Shape} {a : Roots} {oracle : Heap.Oracle} {u : Nat × Call}

theorem Code.Free.of_empty (free : ∀ d, dst ≤ d → s d = none) : Free s dst c := by
  induction c generalizing dst with
  | done => trivial
  | call g more ih => exact ⟨⟨free _ (by omega),free _ (by omega)⟩,ih fun _ _ => free _ (by omega)⟩
  | loop _ _ _ _ a b => exact ⟨a fun _ _ => free _ (by omega),b fun _ _ => free _ (by omega)⟩
  | branch _ _ _ _ _ _ a b h =>
    exact ⟨a fun _ _ => free _ (by omega),b fun _ _ => free _ (by omega),h fun _ _ => free _ (by omega)⟩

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
  | loop _ _ _ _ a b =>
    rw [Code.slots] at stable
    rw [Free] at ok ⊢
    exact ⟨a ok.1 (fun _ _ _ => stable _ (by omega) (by omega)),
      b ok.2 (fun _ _ _ => stable _ (by omega) (by omega))⟩
  | branch _ _ _ _ _ _ a b h =>
    rw [Code.slots] at stable
    rw [Free] at ok ⊢
    exact ⟨a ok.1 (fun _ _ _ => stable _ (by omega) (by omega)),
      b ok.2.1 (fun _ _ _ => stable _ (by omega) (by omega)),
      h ok.2.2 (fun _ _ _ => stable _ (by omega) (by omega))⟩

theorem seed_mono (b : Bool) (left : i ≤ q.l) (right : j ≤ q.m) :
    seed b i j ≤ seed b q.l q.m := by unfold seed; split <;> assumption

theorem Code.within (pre : i ≤ q.l) (pre' : j ≤ q.m)
    (bounded : c.Bounded q.sizes.length) (fit : c.Accept q limit) (le : k ≤ limit) :
    Within q.sizes (c.attempts oracle x i j k cursor a) := by
  induction c generalizing k limit cursor a with
  | done => simp [Within,attempts]
  | call g more ih =>
    rw [Bounded] at bounded
    rw [Accept] at fit
    intro u mem
    rw [attempts] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨bounded.1,fits_mono fit.1 le⟩
    exact ih bounded.2 fit.2 le u tail
  | loop b cap body rest h next =>
    rw [Bounded] at bounded
    rw [Accept] at fit
    intro u mem
    simp only [attempts,List.mem_append] at mem
    rcases mem with hit | later
    · have high := Nat.le_trans (seed_mono b pre pre') fit.1
      exact tour_all (fun _ _ _ _ => h bounded.2.1 (fit.2.1 (by omega)) (by omega)) u hit
    exact next bounded.2.2 fit.2.2 le u later
  | branch _ _ _ _ _ _ yes no next =>
    rw [Bounded] at bounded
    rw [Accept] at fit
    obtain ⟨_,_,_,_,byes,bno,bnext⟩ := bounded
    intro u mem
    simp only [attempts,List.mem_append] at mem
    rcases mem with hit | later
    · split at hit
      · exact yes byes fit.2.1 le u hit
      exact no bno fit.2.2.1 le u hit
    exact next bnext fit.2.2.2 le u later

theorem Shape.within (bounded : q.Bounded) (safe : q.Safe)
    (pre : i ≤ q.l) (pre' : j ≤ q.m) :
    Within q.sizes (q.schedule oracle x i j cursor a) :=
  Code.within pre pre' bounded.2.2.2.1 safe pre

theorem Code.attempted (off : c.writes r = false)
    (mem : u ∈ c.attempts oracle x i j k cursor a) :
    r ≠ u.2.a.root ∧ r ≠ u.2.c.root := by
  induction c generalizing k cursor a u with
  | done => contradiction
  | call _ _ ih =>
    simp only [writes,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at off
    rw [attempts] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨Ne.symm off.1.1,Ne.symm off.1.2⟩
    exact ih off.2 tail
  | loop _ _ _ _ body next =>
    rw [writes,Bool.or_eq_false_iff] at off
    simp only [attempts,List.mem_append] at mem
    rcases mem with hit | later
    · exact tour_all (fun _ _ _ _ _ m => body off.1 m) u hit
    exact next off.2 later
  | branch _ _ _ _ _ _ yes no next =>
    simp only [writes,Bool.or_eq_false_iff] at off
    simp only [attempts,List.mem_append] at mem
    rcases mem with hit | later
    · split at hit
      · exact yes off.1.1 hit
      exact no off.1.2 hit
    exact next off.2 later

theorem Shape.untouched (root : r < q.sizes.length) (off : r ∉ cuts q.sizes.length q.code) :
    effect oracle x (q.schedule oracle x i j cursor a) cursor a r = a r := by
  have free : q.code.writes r = false := by
    cases h : q.code.writes r
    · rfl
    exact False.elim (off (mem_cuts.mpr ⟨root,h⟩))
  have keep : ∀ u ∈ q.schedule oracle x i j cursor a, r ≠ u.2.a.root ∧ r ≠ u.2.c.root :=
    fun _ m => Code.attempted free m
  generalize q.schedule oracle x i j cursor a = ys at *
  induction ys generalizing cursor a with
  | nil => rfl
  | cons pair more ih =>
    obtain ⟨k,g⟩ := pair
    have first := keep _ List.mem_cons_self
    rw [effect,ih (fun u m => keep u (List.mem_cons_of_mem _ m))]
    split
    · rw [Call.changed,if_neg first.1,if_neg first.2]
    rfl

end Makoto.S1.Dispatch
