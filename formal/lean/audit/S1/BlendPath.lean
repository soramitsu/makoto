import BlendSyntax

/-! Test addresses in this check are absolute. A cut changes the current
index but need not destroy comparisons on unchanged roots. A call can
replace an entire half-open range, including cells not touched by the
specific implementation of the helper. -/
namespace Makoto.S1.Blend

def Band.points (u : Band) := List.range' u.lo (u.hi+1-u.lo)

theorem Band.mem_points {k : Nat} {u : Band} : k ∈ u.points ↔ u.Has k := by
  rw [points,List.mem_range'_1]
  unfold Has
  omega

def outside (k : Nat) (p : Test) (arg : Forest.Arg) : Bool :=
  p.r != arg.root || p.o < k + arg.lo || k + arg.hi ≤ p.o

def across (hist : List Test) (k : Nat) (g : Forest.Call) :=
  hist.filter fun p => outside k p g.a && outside k p g.c

-- Both possible arms must preserve a byte for the continuation to use it.
-- At loop exits the generated fresh array has only size and byte constraints.
def Code.keeps (k : Nat) (p : Test) : Code → Bool
  | .done => true
  | .call g more => (outside k p g.a && outside k p g.c) && more.keeps k p
  | .loop _ _ _ body more => !(body.writes p.r) && more.keeps k p
  | .branch _ _ _ y z more => (y.keeps k p && z.keeps k p) && more.keeps k p

def shared (hist : List Test) (k : Nat) (y z : Code) :=
  hist.filter fun p => y.keeps k p && z.keeps k p

theorem Code.keeps_of_off {c : Code} {p : Test} {k : Nat}
    (off : c.writes p.r = false) : c.keeps k p = true := by
  induction c with
  | done => rfl
  | call g more tail =>
    simp only [writes,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at off
    simp [keeps,outside,Ne.symm off.1.1,Ne.symm off.1.2,tail off.2]
  | loop _ _ _ _ _ _ tail =>
    rw [writes,Bool.or_eq_false_iff] at off
    simp [keeps,off.1,tail off.2]
  | branch _ _ _ _ _ _ left right tail =>
    simp only [writes,Bool.or_eq_false_iff] at off
    simp [keeps,left off.1.1,right off.1.2,tail off.2]

def Band.single (k : Nat) : Band := ⟨k,k⟩

def Code.Path (q : Shape) (k : Nat) (hist : List Test) : Code → Prop
  | .done => True
  | .call g more => g.Fits q.sizes k ∧ more.Path q k (across hist k g)
  | .loop b cap f body more =>
    seed b q.l q.m ≤ cap ∧
    (0 < cap → (Band.single k).Fits cap (q.factor f) ∧
      ∀ j ∈ ((Band.single k).next cap (q.factor f)).points,
        body.Path q j (retain hist body.writes)) ∧
    more.Path q k (retain hist body.writes)
  | .branch r o t y z more =>
    k+o < Forest.size q.sizes r ∧
    (allows hist r (k+o) t true = true → y.Path q k (⟨r,k+o,t,true⟩::hist)) ∧
    (allows hist r (k+o) t false = true → z.Path q k (⟨r,k+o,t,false⟩::hist)) ∧
    more.Path q k (shared hist k y z)

def Shape.Guarded (q : Shape) :=
  ∀ k ∈ (Band.mk q.low q.l).points, q.code.Path q k []

instance decidePath (q : Shape) (k : Nat) (hist : List Test) :
    (c : Code) → Decidable (c.Path q k hist)
  | .done => isTrue True.intro
  | .call g more =>
    letI := decidePath q k (across hist k g) more
    by rw [Code.Path]; infer_instance
  | .loop _ _ _ body more =>
    letI := fun j => decidePath q j (retain hist body.writes) body
    letI := decidePath q k (retain hist body.writes) more
    by rw [Code.Path]; unfold Band.Fits; infer_instance
  | .branch r o t y z more =>
    letI := decidePath q k (⟨r,k+o,t,true⟩::hist) y
    letI := decidePath q k (⟨r,k+o,t,false⟩::hist) z
    letI := decidePath q k (shared hist k y z) more
    by rw [Code.Path]; infer_instance

instance (q : Shape) : Decidable q.Guarded := by unfold Shape.Guarded; infer_instance

variable {hist old : List Test} {k r o t : Nat} {side : Bool} {q : Shape} {u : Band} {c : Code}

def Covers (k : Nat) (old hist : List Test) :=
  ∀ p ∈ old, Test.mk p.r (k+p.o) p.t p.side ∈ hist

theorem Covers.retain_both (cov : Covers k old hist) (w : Nat → Bool) :
    Covers k (retain old w) (retain hist w) := by
  intro p hp
  obtain ⟨mem,off⟩ := List.mem_filter.mp hp
  exact List.mem_filter.mpr ⟨cov _ mem,off⟩

theorem Covers.branch (cov : Covers k old hist) (possible : allows hist r (k+o) t side = true) :
    allows old r o t side = true ∧
    Covers k (⟨r,o,t,side⟩::old) (⟨r,k+o,t,side⟩::hist) := by
  constructor
  · apply List.all_eq_true.mpr
    intro p hp
    simpa [bne_iff_ne] using List.all_eq_true.mp possible _ (cov p hp)
  intro p hp
  rcases List.mem_cons.mp hp with rfl | mem
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (cov p mem)

theorem Code.Accept.path (ok : c.Accept q u old) (has : u.Has k)
    (cov : Covers k old hist) : c.Path q k hist := by
  induction c generalizing k u old hist with
  | done => trivial
  | call g more ih =>
    rw [Accept] at ok
    refine ⟨fits_mono ok.1 has.2,ih ok.2 has ?_⟩
    intro p hp
    obtain ⟨mem,off⟩ := List.mem_filter.mp hp
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff,beq_eq_false_iff_ne] at off
    exact List.mem_filter.mpr ⟨cov p mem,by simp [outside,Ne.symm off.1,Ne.symm off.2]⟩
  | loop b cap f body more inner next =>
    rw [Accept] at ok
    refine ⟨ok.1,?_,next ok.2.2 has (cov.retain_both _)⟩
    intro pos
    obtain ⟨fits,each⟩ := ok.2.1 pos
    unfold Band.Has at has
    refine ⟨?_,?_⟩
    · simp only [Band.single,Band.Fits] at fits ⊢
      exact ⟨fits.1,fits.2.1,fits.2.2.1,by omega,by omega⟩
    intro j hj
    apply inner each _ (by simp [Covers])
    simp only [Band.mem_points,Band.Has,Band.next,Band.single] at hj ⊢
    omega
  | branch r o t y z more yes no next =>
    rw [Accept] at ok
    refine ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_right has.2 _) ok.1,
      fun h => yes (ok.2.1 (cov.branch h).1) has (cov.branch h).2,
      fun h => no (ok.2.2.1 (cov.branch h).1) has (cov.branch h).2,
      next ok.2.2.2 has ?_⟩
    intro p hp
    obtain ⟨mem,off⟩ := List.mem_filter.mp hp
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff] at off
    exact List.mem_filter.mpr ⟨cov p mem,Bool.and_eq_true_iff.mpr
      ⟨keeps_of_off off.1,keeps_of_off off.2⟩⟩

theorem Shape.Safe.guarded (safe : q.Safe) : q.Guarded :=
  fun _ mem => Code.Accept.path safe (Band.mem_points.mp mem) (by simp [Covers])

end Makoto.S1.Blend
