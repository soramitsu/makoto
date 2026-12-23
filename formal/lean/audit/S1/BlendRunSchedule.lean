import BlendCells
import BlendRunCode
import DispatchRunGuard

/-! The predicted schedule depends on the current roots, payload,
oracle and cursor. Every loop visit and continuation sees the effects
of all earlier attempts, including those in a selected arm. -/
namespace Makoto.S1.Blend
open Forest (Roots Call Attempts Within effect)
open Grid (Visit tour tour_all)
open Dispatch (takeYes)

def Code.attempts (oracle : Heap.Oracle) (x : Int) (i j : Nat) (cs : Nat → Int) : Code → Visit
  | .done,_,_,_ => []
  | .call g more,k,cursor,a =>
    (k,g) :: more.attempts oracle x i j cs k (cursor+1) (if oracle cursor then g.changed k x a else a)
  | .loop b _ f body more,k,cursor,a =>
    let visit := fun u => body.attempts oracle x i j cs (index k u (cs f))
    let xs := tour oracle x visit (seed b i j) cursor a
    xs ++ more.attempts oracle x i j cs k (cursor+xs.length) (effect oracle x xs cursor a)
  | .branch r o t y z more,k,cursor,a =>
    let xs := if takeYes r o t k a then y.attempts oracle x i j cs k cursor a
      else z.attempts oracle x i j cs k cursor a
    xs ++ more.attempts oracle x i j cs k (cursor+xs.length) (effect oracle x xs cursor a)

def Shape.schedule (q : Shape) (oracle : Heap.Oracle) (x : Int) (i j : Nat)
    (cs : Nat → Int) (cursor : Nat) (a : Roots) :=
  q.code.attempts oracle x i j cs i cursor a

def Code.Free (s : Frame) : Nat → Code → Prop
  | _,.done => True
  | dst,.call _ more => (s dst = none ∧ s (dst+1) = none) ∧ Free s (dst+14) more
  | dst,.loop _ _ _ body more => Free s (dst+8) body ∧ Free s (dst+8+body.slots) more
  | dst,.branch _ _ _ y z more => Free s (dst+4) y ∧ Free s (dst+4+y.slots) z ∧
      Free s (dst+4+y.slots+z.slots) more

variable {s t : Frame} {dst i j k r cursor : Nat} {x : Int} {c : Code} {cs : Nat → Int}
  {q : Shape} {a : Roots} {oracle : Heap.Oracle} {u : Nat × Call}

theorem Code.Free.of_empty (free : ∀ d, dst ≤ d → s d = none) : Free s dst c := by
  induction c generalizing dst with
  | done => trivial
  | call g more ih => exact ⟨⟨free _ (by omega),free _ (by omega)⟩,ih fun _ _ => free _ (by omega)⟩
  | loop _ _ _ _ _ a b => exact ⟨a fun _ _ => free _ (by omega),b fun _ _ => free _ (by omega)⟩
  | branch _ _ _ _ _ _ a b h =>
    exact ⟨a fun _ _ => free _ (by omega),b fun _ _ => free _ (by omega),
      h fun _ _ => free _ (by omega)⟩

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
  | branch _ _ _ _ _ _ a b h =>
    rw [Code.slots] at stable
    rw [Free] at ok ⊢
    exact ⟨a ok.1 (fun _ _ _ => stable _ (by omega) (by omega)),
      b ok.2.1 (fun _ _ _ => stable _ (by omega) (by omega)),
      h ok.2.2 (fun _ _ _ => stable _ (by omega) (by omega))⟩

theorem seed_mono (b : Bool) (left : i ≤ q.l) (right : j ≤ q.m) :
    seed b i j ≤ seed b q.l q.m := by unfold seed; split <;> assumption

theorem Seen.empty : Seen [] k a := by simp [Seen]

theorem Seen.extend {hist : List Test} {o t : Nat} {y : Bool}
    (prior : Seen hist k a) (eq : takeYes r o t k a = y) : Seen (⟨r,o,t,y⟩::hist) k a := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | m
  · exact eq
  exact prior p m

theorem Code.attempted (off : c.writes r = false)
    (mem : u ∈ c.attempts oracle x i j cs k cursor a) :
    r ≠ u.2.a.root ∧ r ≠ u.2.c.root := by
  induction c generalizing k cursor a u with
  | done => contradiction
  | call _ _ ih =>
    simp only [writes,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at off
    rw [attempts] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨Ne.symm off.1.1,Ne.symm off.1.2⟩
    exact ih off.2 tail
  | loop _ _ _ _ _ body next =>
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

theorem effect_off {ys : Attempts}
    (keep : ∀ u ∈ ys, r ≠ u.2.a.root ∧ r ≠ u.2.c.root) :
    effect oracle x ys cursor a r = a r := by
  induction ys generalizing cursor a with
  | nil => rfl
  | cons pair more ih =>
    obtain ⟨k,g⟩ := pair
    have first := keep _ List.mem_cons_self
    rw [effect,ih (fun u m => keep u (List.mem_cons_of_mem _ m))]
    split
    · rw [Call.changed,if_neg first.1,if_neg first.2]
    rfl

theorem Seen.after_call {hist : List Test} (prior : Seen hist k a) (g : Call)
    (grant : Bool) (x : Int) :
    Seen (retain hist (fun r => g.a.root == r || g.c.root == r)) k
      (if grant then g.changed k x a else a) := by
  apply prior.after
  intro r safe
  simp only [Bool.or_eq_false_iff,beq_eq_false_iff_ne] at safe
  split
  · rw [Call.changed,if_neg (Ne.symm safe.1),if_neg (Ne.symm safe.2)]
  rfl

theorem absolute (r o t k : Nat) (a : Roots) :
    takeYes r (k+o) t 0 a = takeYes r o t k a := by simp [takeYes]

theorem Seen.across {hist : List Test} {ns : List Nat} {g : Call}
    (prior : Seen hist 0 a) (fit : g.Fits ns k) (grant : Bool) (x : Int) :
    Seen (Blend.across hist k g) 0 (if grant then g.changed k x a else a) := by
  intro p hp
  obtain ⟨mem,off⟩ := List.mem_filter.mp hp
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp off
  have initial := prior p mem
  have preserved :
      ((if grant then g.changed k x a else a) p.r)[p.o]? = (a p.r)[p.o]? := by
    split
    · rw [Call.changed]
      split
      · next h =>
          have := outside_iff.mp left h
          have := fit.1.1
          exact List.getElem?_set_ne (by omega)
      split
      · next h =>
          have := outside_iff.mp right h
          have := fit.2.2.1
          exact List.getElem?_set_ne (by omega)
      rfl
    rfl
  simpa only [takeYes,Nat.zero_add,preserved] using initial

theorem Seen.visit {hist : List Test} {body : Code}
    (prior : Seen (retain hist body.writes) 0 a) :
    Seen (retain hist body.writes) 0
      (effect oracle x (body.attempts oracle x i j cs k cursor a) cursor a) := by
  intro p hp
  have off : body.writes p.r = false := by simpa using (List.mem_filter.mp hp).2
  have eq := effect_off (oracle := oracle) (x := x)
    (fun u m => Code.attempted (i := i) (j := j) (cs := cs) (k := k)
      (oracle := oracle) (x := x) (cursor := cursor) (a := a) off (u := u) m)
    (cursor := cursor) (a := a)
  simpa only [takeYes,eq] using prior p hp

theorem tour_preserved {visit : Visit} {inv : Roots → Prop} {p : Nat × Call → Prop}
    (start : inv a)
    (keep : ∀ k < i, ∀ c b, inv b → inv (effect oracle x (visit k c b) c b))
    (each : ∀ k < i, ∀ c b, inv b → ∀ u ∈ visit k c b, p u) :
    ∀ u ∈ tour oracle x visit i cursor a, p u := by
  induction i generalizing cursor a with
  | zero => simp [tour]
  | succ i ih =>
    intro u mem
    rw [tour] at mem
    rcases List.mem_append.mp mem with first | tail
    · exact each i (by omega) _ _ start u first
    exact ih (keep i (by omega) cursor a start) (fun k lt => keep k (by omega))
      (fun k lt => each k (by omega)) u tail

theorem Seen.after_loop {pos : Nat} {hist : List Test} (prior : Seen hist pos a) (body : Code)
    (f count : Nat) :
    let visit := fun u => body.attempts oracle x i j cs (index k u (cs f))
    let xs := tour oracle x visit count cursor a
    Seen (retain hist body.writes) pos (effect oracle x xs cursor a) := by
  apply prior.after
  intro r off
  apply effect_off
  exact tour_all (fun _ _ _ _ _ m => Code.attempted off m)

theorem Seen.after_branch {pos : Nat} {hist : List Test} (prior : Seen hist pos a) (y z : Code) (side : Bool) :
    let xs := if side then y.attempts oracle x i j cs k cursor a
      else z.attempts oracle x i j cs k cursor a
    Seen (retain hist (fun r => y.writes r || z.writes r)) pos (effect oracle x xs cursor a) := by
  apply prior.after
  intro r off
  rw [Bool.or_eq_false_iff] at off
  apply effect_off
  intro u mem
  split at mem
  · exact Code.attempted off.1 mem
  exact Code.attempted off.2 mem

theorem Code.kept {p : Test} {ns : List Nat} (keep : c.keeps k p = true)
    (seen : Seen [p] 0 a) (fit : Within ns (c.attempts oracle x i j cs k cursor a)) :
    Seen [p] 0 (effect oracle x (c.attempts oracle x i j cs k cursor a) cursor a) := by
  induction c generalizing cursor a with
  | done => exact seen
  | call g more tail =>
    rw [keeps,Bool.and_eq_true] at keep
    rw [attempts] at fit ⊢
    apply tail _ (show Seen [p] 0 (if oracle cursor then g.changed k x a else a) from ?_)
      (fun v m => fit v (List.mem_cons_of_mem _ m))
    · exact keep.2
    simpa [Blend.across,keep.1] using seen.across (fit _ List.mem_cons_self).2 (oracle cursor) x
  | loop b cap f body rest _ tail =>
    rw [keeps,Bool.and_eq_true,Bool.not_eq_true'] at keep
    rw [attempts] at fit ⊢
    rw [Forest.effect_append]
    apply tail keep.2 _ (fun v m => fit v (List.mem_append.mpr (Or.inr m)))
    simpa [retain,keep.1] using seen.after_loop (i := i) (j := j) (cs := cs)
      (k := k) (cursor := cursor) (oracle := oracle) (x := x) body f (seed b i j)
  | branch r o t y z more left right tail =>
    simp only [keeps,Bool.and_eq_true] at keep
    rw [attempts] at fit ⊢
    rw [Forest.effect_append]
    apply tail keep.2 _ (fun v m => fit v (List.mem_append.mpr (Or.inr m)))
    split at fit <;> rename_i side_ok <;> simp only [side_ok,if_true]
    · exact left keep.1.1 seen fun v m => fit v (List.mem_append.mpr (Or.inl m))
    exact right keep.1.2 seen fun v m => fit v (List.mem_append.mpr (Or.inl m))

theorem Seen.shared {hist : List Test} {ns : List Nat} (seen : Seen hist 0 a)
    (y z : Code) (side : Bool)
    (fit : Within ns (if side then y.attempts oracle x i j cs k cursor a
      else z.attempts oracle x i j cs k cursor a)) :
    Seen (Blend.shared hist k y z) 0 (effect oracle x (if side then
      y.attempts oracle x i j cs k cursor a else z.attempts oracle x i j cs k cursor a) cursor a) := by
  intro p hp
  obtain ⟨mem,keep⟩ := List.mem_filter.mp hp
  obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp keep
  have one : Seen [p] 0 a := by simpa [Seen] using seen p mem
  split at fit <;> rename_i side_ok <;> simp only [side_ok,if_true]
  · exact Code.kept l one fit _ List.mem_cons_self
  exact Code.kept h one fit _ List.mem_cons_self

theorem Code.within {hist : List Test}
    (pre : i ≤ q.l) (pre' : j ≤ q.m) (coeff : q.Input cs)
    (bounded : c.Bounded q.sizes.length q.factors.length) (fit : c.Path q k hist)
    (seen : Seen hist 0 a) :
    Within q.sizes (c.attempts oracle x i j cs k cursor a) := by
  induction c generalizing k hist cursor a with
  | done => simp [Within,attempts]
  | call g more ih =>
    rw [Bounded] at bounded
    rw [Path] at fit
    intro u mem
    rw [attempts] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨bounded.1,fit.1⟩
    exact ih bounded.2 fit.2 (seen.across fit.1 (oracle cursor) x) u tail
  | loop b cap f body rest h next =>
    rw [Bounded] at bounded
    rw [Path] at fit
    intro u mem
    simp only [attempts,List.mem_append] at mem
    rcases mem with hit | later
    · have high := Nat.le_trans (seed_mono b pre pre') fit.1
      refine tour_preserved (p := fun v => v.2.Bounded q.sizes.length ∧ v.2.Fits q.sizes v.1)
        (inv := Seen (retain hist body.writes) 0) (seen.after fun _ _ => rfl)
        (fun _ _ _ _ kept => kept.visit) ?_ u hit
      intro m lt c a' kept
      obtain ⟨safe,valid⟩ := fit.2.1 (by omega)
      have val := Band.eval (k := k) safe ⟨Nat.le_refl _,Nat.le_refl _⟩ (show m < cap by omega) (coeff f bounded.2.1)
      exact h bounded.2.2.1 (valid _ (Band.mem_points.mpr val.2.2.2.2.2)) kept
    exact next bounded.2.2.2 fit.2.2 (seen.after_loop body f (seed b i j)) u later
  | branch root o t y z _ yes no next =>
    rw [Bounded] at bounded
    rw [Path] at fit
    obtain ⟨_,_,_,_,byes,bno,bnext⟩ := bounded
    have chosen : Within q.sizes (if takeYes root o t k a then
        y.attempts oracle x i j cs k cursor a else z.attempts oracle x i j cs k cursor a) := by
      cases eq : takeYes root o t k a with
      | true =>
        have here := (absolute root o t k a).trans eq
        exact yes byes (fit.2.1 (allows_ok seen here)) (seen.extend here)
      | false =>
        have here := (absolute root o t k a).trans eq
        exact no bno (fit.2.2.1 (allows_ok seen here)) (seen.extend here)
    intro u mem
    simp only [attempts,List.mem_append] at mem
    rcases mem with hit | later
    · exact chosen u hit
    exact next bnext fit.2.2.2 (seen.shared y z _ chosen) u later

theorem Shape.Guarded.within (bounded : q.Bounded) (safe : q.Guarded)
    (low : q.low ≤ i) (pre : i ≤ q.l) (pre' : j ≤ q.m) (coeff : q.Input cs) :
    Within q.sizes (q.schedule oracle x i j cs cursor a) :=
  Code.within pre pre' coeff bounded.2.2.2.2.2.1 (safe i (Band.mem_points.mpr ⟨low,pre⟩)) Seen.empty

theorem Shape.within (bounded : q.Bounded) (safe : q.Safe)
    (low : q.low ≤ i) (pre : i ≤ q.l) (pre' : j ≤ q.m) (coeff : q.Input cs) :
    Within q.sizes (q.schedule oracle x i j cs cursor a) :=
  Shape.Guarded.within bounded safe.guarded low pre pre' coeff

theorem Shape.untouched (root : r < q.sizes.length) (off : r ∉ cuts q.sizes.length q.code) :
    effect oracle x (q.schedule oracle x i j cs cursor a) cursor a r = a r := by
  have free : q.code.writes r = false := by
    cases h : q.code.writes r
    · rfl
    exact False.elim (off (mem_cuts.mpr ⟨root,h⟩))
  exact effect_off fun _ m => Code.attempted free m

end Makoto.S1.Blend
