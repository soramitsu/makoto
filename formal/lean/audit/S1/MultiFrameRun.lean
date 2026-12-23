import MultiFrameStep

/-! Preserve both watched cells after every prefix of attempts, including
the prefixes that end at either loop cut. Account for every ownership
slot and the origin of every resulting array cell. -/
namespace Makoto.S1.MultiFrame
open Forest (Roots State Action Attempts Within effect trace Provenance written)

variable {q : Shape} {a : Roots} {x : Int} {i j c d : Nat} {oracle : Heap.Oracle}
  {xs : Attempts}

theorem positions (safe : q.Safe) (steps : j ≤ q.m) :
    ∀ u ∈ schedule q oracle x i j c a, u.2 = q.call ∧ q.Live ∧ i ≤ u.1 ∧ u.1 ≤ i + q.span := by
  apply Grid.tour_all
  intro n lt d y
  apply Grid.tour_all
  intro m le e z u mem
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨live,hi⟩ := reached safe steps lt le
  exact ⟨rfl,live,by dsimp; omega,by dsimp; omega⟩

theorem within (bound : q.Bounded) (safe : q.Safe) (lim : i ≤ q.l) (steps : j ≤ q.m)
    (sub : xs ⊆ schedule q oracle x i j c a) : Within q.sizes xs := by
  intro u mem
  obtain ⟨call,live,_,hi⟩ := positions safe steps u (sub mem)
  rw [call]
  exact ⟨bound.2.2.2.2.2.1,Dispatch.fits_mono (safe.2.2.2.1 live).1 (by omega)⟩

theorem untouched (safe : q.Safe) (steps : j ≤ q.m)
    (sub : xs ⊆ schedule q oracle x i j c a) :
    ¬ written oracle 0 (i+q.left) xs d ∧ ¬ written oracle 2 (i+q.right) xs d := by
  induction xs generalizing d with
  | nil => exact ⟨id,id⟩
  | cons u more ih =>
    obtain ⟨k,g⟩ := u
    obtain ⟨call,live,lo,hi⟩ := positions safe steps (k,g) (sub List.mem_cons_self)
    change g = q.call at call
    subst g
    obtain ⟨fit,left,right⟩ := safe.2.2.2.1 live
    have la : q.a < q.b := fit.1.1
    have lc : q.e < q.f := fit.2.2.1
    have tail := ih (d := d+1) (fun _ mem => sub (List.mem_cons_of_mem _ mem))
    dsimp only at lo hi
    rw [written,written]
    constructor
    · rintro (⟨_,hit⟩|later)
      · simp [Shape.call] at hit
        omega
      exact tail.1 later
    rintro (⟨_,hit⟩|later)
    · simp [Shape.call] at hit
      omega
    exact tail.2 later

theorem provenance (bound : q.Bounded) (safe : q.Safe)
    (len : ∀ r, r < 3 → (a r).length = Forest.size q.sizes r)
    (lim : i ≤ q.l) (steps : j ≤ q.m) (sub : xs ⊆ schedule q oracle x i j c a) :
    Provenance xs oracle c x a (effect oracle x xs c a) := by
  have reads (r u : Nat) : (effect oracle x xs c a r)[u]? =
      (trace oracle xs c (.cell r u)).get a x :=
    Forest.trace_get (within bound safe lim steps sub) len (.cell r u)
  refine ⟨reads,?_,?_⟩
  · intro r u off
    rw [reads,Forest.trace_off off]
    rfl
  intro r u draw src
  obtain ⟨lo,hi,yes⟩ := Forest.trace_box src
  exact ⟨lo,hi,yes,(reads r u).trans (by rw [src]; rfl)⟩

def Stable (q : Shape) (i : Nat) (a b : Roots) :=
  (b 0)[i+q.left]? = (a 0)[i+q.left]? ∧ (b 2)[i+q.right]? = (a 2)[i+q.right]?

theorem stable_prefix (bound : q.Bounded) (safe : q.Safe)
    (len : ∀ r, r < 3 → (a r).length = Forest.size q.sizes r)
    (lim : i ≤ q.l) (steps : j ≤ q.m) :
    ∀ k, Stable q i a (effect oracle x ((schedule q oracle x i j c a).take k) c a) := by
  intro k
  have sub : (schedule q oracle x i j c a).take k ⊆ schedule q oracle x i j c a :=
    fun _ h => List.mem_of_mem_take h
  have p := provenance bound safe len lim steps sub
  obtain ⟨left,right⟩ := untouched (d := c) safe steps sub
  exact ⟨p.frame _ _ left,p.frame _ _ right⟩

theorem post_of_eq {a b : Roots} {r z lo hi : Nat} (same : (b r)[i+z]? = (a r)[i+z]?)
    (le : lo ≤ hi) (yes : Dispatch.takeYes r z lo i a = true) :
    Dispatch.takeYes r z hi i b = true := by
  unfold Dispatch.takeYes at yes ⊢
  rw [same]
  split at yes
  · exact decide_eq_true (Int.lt_of_lt_of_le (of_decide_eq_true yes) (Int.ofNat_le.mpr le))
  contradiction

def CorrectRun (q : Shape) (proc : Heap.Oracle → Nat → Action) :=
  ∀ (oracle : Heap.Oracle) (c i j : Nat) (a : Roots) (x : Int),
    (∀ r, r < 3 → (a r).length = Forest.size q.sizes r) →
    (∀ r, r < 3 → Forest.Bytes (a r)) → Ty.u8.Fits x → i ≤ q.l → j ≤ q.m →
    let xs := schedule q oracle x i j c a
    let out := effect oracle x xs c a
    ∃ t, (∀ fuel, j < fuel → proc oracle fuel (Dispatch.initial 3 a i x j) c = some (t,c+j*j)) ∧
      State q.sizes t out ∧ t 14 = none ∧ t 15 = none ∧ Provenance xs oracle c x a out ∧
      (∀ k, Stable q i a (effect oracle x (xs.take k) c a)) ∧
      (Dispatch.takeYes 0 q.left q.pre i a = true → Dispatch.takeYes 0 q.left q.post i out = true) ∧
      (Dispatch.takeYes 2 q.right q.pre' i a = true → Dispatch.takeYes 2 q.right q.post' i out = true)

def Shape.Correct (q : Shape) := CorrectRun q (run q)

theorem Shape.correct (bound : q.Bounded) (safe : q.Safe) : q.Correct := by
  intro oracle c i j a x len bytes small lim steps
  let s := Dispatch.initial 3 a i x j
  have base : State q.sizes (Forest.initial 3 a i x) a := ⟨fun _ lt => if_pos lt,len,bytes⟩
  have state : State q.sizes s a := base.slot _ (by change 3 ≤ 5; decide)
  have ready : Grid.Ready q.sizes s a x 11 := by
    refine ⟨state,rfl,?_⟩
    intro n hn
    rcases hn with rfl|rfl <;> exact ⟨rfl,rfl⟩
  obtain ⟨t,done,final,_⟩ := nested_ok (oracle := oracle) (c := c)
    bound safe small ready rfl rfl lim steps
  rw [schedule_length] at done
  have free := final.free 14 (.inl rfl)
  have stable := stable_prefix (oracle := oracle) (c := c) (x := x) bound safe len lim steps
  have exit := stable (schedule q oracle x i j c a).length
  rw [List.take_length] at exit
  exact ⟨t,done,final.base,free.1,free.2,provenance bound safe len lim steps (fun _ h => h),
    stable,post_of_eq exit.1 safe.2.2.2.2.1,post_of_eq exit.2 safe.2.2.2.2.2⟩

end Makoto.S1.MultiFrame
