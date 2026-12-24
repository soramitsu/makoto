import TrajectoryStep

/-! Forget the PCs and words used for specialization, and every
intermediate state. Evaluation of the reference interpreter consumes
only the fixed image, code reader, initial machine and step count. -/
namespace NiuePay.Trajectory
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

def steps (code : Code) (img : Image) : Nat → Work → Option Work :=
  Nat.rec some (fun _ rest s => (step code img s).bind rest)

variable {code : Code} {img : Image} {fetch : Reader}

theorem steps_add (n m : Nat) (s : Work) :
    steps code img (n+m) s = (steps code img n s).bind (steps code img m) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add]
    change (step code img s).bind (steps code img (n+m)) =
      ((step code img s).bind (steps code img n)).bind (steps code img m)
    cases step code img s with
    | none => rfl
    | some t => exact ih t

def Fits (s : Work) := ∀ i, 65 ≤ i → s.regs i = 0

theorem fits (s : Frame) : Fits (beginBlock s) := by
  intro i hi
  simp only [beginBlock,inflate]
  rw [List.getElem?_eq_none (by exact hi)]
  rfl

theorem restore {s : Work} (h : Fits s) : beginBlock (endBlock s) = s := by
  have same : inflate (flatten s.regs) = s.regs := by
    funext i
    change (((List.range 65).map s.regs)[i]?).getD 0 = s.regs i
    by_cases hi : i < 65
    · simp [hi]
    · simp [hi,h i (by omega)]
  simp [beginBlock,endBlock,same]

theorem fits_step {s t : Work} (ok : step code img s = some t) : Fits t := by
  unfold step at ok
  simp only [bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,e,_,c⟩ := ok
  unfold commit at c
  split at c
  · cases c
    intro i hi
    simp [applyWrites,Nat.not_lt.mpr hi]
  · split at c
    · simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at c
      obtain ⟨_,_,rfl⟩ := c
      intro i hi
      simp [applyWrites,Nat.not_lt.mpr hi]
    · cases c
      intro i hi
      simp [applyWrites,Nat.not_lt.mpr hi]

def Listed (code : Code) (xs : List (Nat × Nat)) : Bool :=
  xs.all fun x => code x.1 == some x.2

private theorem unfoldBlock (xs : List (Nat × Nat)) (read : Valid img fetch)
    (loaded : Listed code xs = true) {s : Work} (small : Fits s)
    (ok : (xs.foldl (tick fetch) s).ok = true) :
    s.ok = true ∧ Fits (xs.foldl (tick fetch) s) ∧
    steps code img xs.length s = some (xs.foldl (tick fetch) s) := by
  induction xs generalizing s with
  | nil => exact ⟨ok,small,rfl⟩
  | cons x xs ih =>
    simp only [Listed,List.all_cons,Bool.and_eq_true,beq_iff_eq] at loaded
    have stay : (tick fetch s x).ok = true := by
      by_cases live : (tick fetch s x).ok = true
      · exact live
      have dead (zs : List (Nat × Nat)) (listed : Listed code zs = true)
          (u : Work) (lost : u.ok ≠ true) : (zs.foldl (tick fetch) u).ok ≠ true := by
        induction zs generalizing u with
        | nil => exact lost
        | cons z zs h =>
          simp only [Listed,List.all_cons,Bool.and_eq_true,beq_iff_eq] at listed
          exact h listed.2 _ (fun good => lost (one read u z listed.1 good).1)
      exact False.elim (dead xs loaded.2 _ live ok)
    obtain ⟨live,first⟩ := one read s x loaded.1 stay
    obtain ⟨_,last,done⟩ := ih loaded.2 (fits_step first) ok
    refine ⟨live,last,?_⟩
    change (step code img s).bind (steps code img xs.length) = _
    rw [first]
    exact done

structure Runs (code : Code) (img : Image) (n : Nat) (s t : Frame) : Prop where
  before : s.ok = true
  after : t.ok = true
  exactRun : steps code img n (beginBlock s) = some (beginBlock t)

theorem Runs.join {i j : Nat} {s t u : Frame}
    (a : Runs code img i s t) (b : Runs code img j t u) :
    Runs code img (i+j) s u := by
  refine ⟨a.before,b.after,?_⟩
  rw [steps_add,a.exactRun]
  exact b.exactRun

abbrev Block := Reader → Frame → Frame

def Verified (code : Code) (n : Nat) (f : Block) : Prop :=
  ∀ {img : Image} {read : Reader}, Valid img read → ∀ s : Frame,
  (f read s).ok = true → Runs code img n s (f read s)

theorem block (xs : List (Nat × Nat)) (loaded : Listed code xs = true)
    (f : Block) (same : ∀ r s, eval xs r s = f r s) : Verified code xs.length f := by
  intro image read h s ok
  rw [← same] at ok ⊢
  obtain ⟨initial,small,done⟩ := unfoldBlock xs h loaded (fits s) ok
  refine ⟨initial,ok,?_⟩
  unfold eval
  rw [restore small]
  exact done

theorem chain {m n : Nat} {f g : Block} (left : Verified code m f)
    (right : Verified code n g) : Verified code (m+n) (fun r s => g r (f r s)) := by
  intro image read h s ok
  have last := right h _ ok
  exact (left h s last.before).join last

theorem repeated {n : Nat} {f : Block} (verified : Verified code n f) (k : Nat) :
    Verified code (k*n) (fun r => rounds (f r) k) := by
  induction k with
  | zero =>
    intro image read h s ok
    rw [Nat.zero_mul]
    exact ⟨ok,ok,rfl⟩
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm]
    exact chain verified ih

#print axioms steps_add
#print axioms restore
#print axioms fits_step
#print axioms block
#print axioms chain
#print axioms repeated
end NiuePay.Trajectory
