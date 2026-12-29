import DataCallStoreFixedRunEffects

/-! Exact outcome of both wire programs on any three bytes and at
    every budget. Fuel exhaustion precedes the step-limit check.
    The invalid constant reaches the intrinsic only if the first step
    is funded. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.FixedSwap
open Schema Goal
open Exchange (byte dst span)
open Generic.Published (builtin)
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

variable {b : Budget} {xs : List UInt8} {n k : Nat}

def answer (xs : List UInt8) (b : Budget) : Good :=
  let t := state false xs.reverse b
  ⟨cfg false 2,t,unit,[{},{}],[t,t]⟩

private theorem stepHere (room : k < b.steps) (pc : k < 2) :
    step machine (program false) b {} (cfg false k) =
      if k = 0 then ⟨.next,.running,cfg false 1⟩ else ⟨.ret,.returned,cfg false 2⟩ := by
  have cases : k = 0 ∨ k = 1 := by omega
  have paid : ¬ b.steps < k+1 := by omega
  have fn : (program false).fns[0]? = some builtin := rfl
  have no : builtin.body = none := rfl
  rcases cases with rfl | rfl <;>
    simp [step,cfg,dispatch,machine,Raw.advance,body,fetch,locking,plan,invoke,
      fn,no,act,paid] <;> omega

private theorem first (len : xs.length = 3) (paid : 0 < b.steps) :
    drive machine engine (program false) (caller false) b (n+1) (cfg false 0) (state false xs b) =
      (drive machine engine (program false) (caller false) b n (cfg false 1)
        (state false xs.reverse b)).before {data := state false xs.reverse b} := by
  have no : spent machine b (cfg false 0) = false := by
    simp [spent,cfg,machine,Raw.advance,body,Nat.ne_of_gt paid]
  have live := shaped (show xs.reverse.length = 3 by simpa using len) b
  simp only [drive,no,Bool.false_eq_true,if_false,swap len b,live,if_true,stepHere paid (by decide)]

private theorem finalStep (len : xs.length = 3) (paid : 1 < b.steps) :
    drive machine engine (program false) (caller false) b (n+1) (cfg false 1) (state false xs b) =
      .success ⟨cfg false 2,state false xs b,unit,[{}],[state false xs b]⟩ := by
  have no : spent machine b (cfg false 1) = false := by
    simp [spent,cfg,machine,Raw.advance,body,paid]
  simp only [drive,no,Bool.false_eq_true,if_false,last,shaped len,if_true,stepHere paid (by decide),
    canFinish len,show (1 = 0) = False by decide]

def expected (bad : Bool) (xs : List UInt8) (b : Budget) (n : Nat) : Result :=
  if b.depth = 0 ∨ n = 0 then .rejected .limit 0 0
  else if b.steps = 0 then .rejected .limit 0 1
  else if bad then .rejected .invalid 0 1
  else if n = 1 then .rejected .limit 1 1
  else if b.steps = 1 then .rejected .limit 1 2
  else .success (answer xs b)

theorem execution (len : xs.length = 3) (bad : Bool) (b : Budget) (n : Nat) :
    entryAt 256 (wire bad) 1 (values xs) b n = expected bad xs b n := by
  rw [entryRead (decoded bad)]
  unfold expected
  by_cases depth : b.depth = 0
  · rw [if_pos (.inl depth),enter,if_pos depth]
  rw [starts (begins len (by omega : 0 < b.depth) bad)]
  cases n with
  | zero => rw [if_pos (.inr rfl)]; rfl
  | succ n =>
    rw [if_neg (by omega)]
    by_cases spent0 : b.steps = 0
    · have stop : spent machine b (cfg bad 0) = true := by
        simp [spent,cfg,machine,Raw.advance,body,spent0]
      rw [if_pos spent0,drive,if_pos stop]; rfl
    rw [if_neg spent0]
    cases bad with
    | true =>
      have ready : spent machine b (cfg true 0) = false := by
        simp [spent,cfg,machine,Raw.advance,body,spent0]
      change drive machine engine (program true) (caller true) b (n+1) (cfg true 0) (state true xs b) = _
      rw [drive,if_neg (by rw [ready]; decide),onePastEffect len]; rfl
    | false =>
      change drive machine engine (program false) (caller false) b (n+1) (cfg false 0) (state false xs b) = _
      rw [first len (by omega : 0 < b.steps),if_neg (by decide : ¬ false = true)]
      cases n with
      | zero => rw [if_pos rfl]; rfl
      | succ n =>
        rw [if_neg (by omega)]
        by_cases spent1 : b.steps = 1
        · have stop : spent machine b (cfg false 1) = true := by
            simp [spent,cfg,machine,Raw.advance,body,spent1]
          rw [if_pos spent1,drive,if_pos stop]; rfl
        rw [if_neg spent1,finalStep (by simpa using len) (by omega : 1 < b.steps)]
        rfl

theorem success (len : xs.length = 3) (depth : 0 < b.depth) (room : 2 ≤ b.steps) (fuel : 2 ≤ n) :
    entryAt 256 (wire false) 1 (values xs) b n = .success (answer xs b) := by
  rw [execution len]
  simp only [expected,if_neg (by omega : ¬ (b.depth = 0 ∨ n = 0)),
    if_neg (by omega : b.steps ≠ 0),Bool.false_eq_true,if_false,
    if_neg (by omega : n ≠ 1),if_neg (by omega : b.steps ≠ 1)]

theorem cutoff (len : xs.length = 3) (short : b.depth = 0 ∨ b.steps < 2 ∨ n < 2) :
    ∃ site ticks, entryAt 256 (wire false) 1 (values xs) b n = .rejected .limit site ticks := by
  rw [execution len]
  simp only [expected,Bool.false_eq_true,if_false]
  repeat' split
  all_goals first | exact ⟨_,_,rfl⟩ | omega

theorem onePast (len : xs.length = 3) (depth : 0 < b.depth) (room : 0 < b.steps) (fuel : 0 < n) :
    entryAt 256 (wire true) 1 (values xs) b n = .rejected .invalid 0 1 := by
  rw [execution len]
  simp [expected,Nat.ne_of_gt depth,Nat.ne_of_gt room,Nat.ne_of_gt fuel]

theorem permutation (len : xs.length = 3) (b : Budget) :
    (answer xs b).state.ticks = 2 ∧ (answer xs b).value = unit ∧
    (answer xs b).memory.live.store.locals = values xs.reverse ∧
    xs.reverse.Perm xs ∧ xs.reverse[0]? = xs[2]? ∧ xs.reverse[1]? = xs[1]? ∧
      xs.reverse[2]? = xs[0]? := by
  obtain ⟨x,y,z,rfl⟩ := three len
  exact ⟨rfl,rfl,rfl,List.reverse_perm _,rfl,rfl,rfl⟩

#print axioms execution
#print axioms success
#print axioms cutoff
#print axioms onePast
#print axioms permutation
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.FixedSwap
