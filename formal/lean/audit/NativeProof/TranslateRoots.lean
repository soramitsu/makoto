import audit.NativeProof.TranslateRootsSource
import audit.NativeProof.Prefix

namespace NativeProof.TranslateRoots
open TranslateRootsSource

/-- The actual call to term(...).prop() returns one complete formula ID or a
classified error. A hypothesis alone may discard an unsupported result. -/
inductive Result where | accepted (id : Nat) | unsupported | failed deriving DecidableEq

abbrev Hyp := Prop × Result
abbrev Roots := List (Nat × Bool)

def readClaim : Result → Option Nat
  | .accepted id => some id
  | .unsupported | .failed => if wholeClaim then none else some 0

def collect : List Hyp → Option Roots
  | [] => some []
  | (_, .accepted id) :: hs => (collect hs).map ((id, hypPositive) :: ·)
  | (_, .unsupported) :: hs => collect hs
  | (_, .failed) :: hs => if rejectFailure then none else collect hs

/-- Length IDs may have been allocated while visiting an ultimately omitted
hypothesis. Their lengths still come from real lists under the valuation. -/
def assemble (c : Result) (hs : List Hyp) (lengths : List (Nat × Nat)) : Option Roots := do
  let id ← readClaim c
  let rs ← collect hs
  return (if reverseHyps then rs.reverse else rs) ++
    lengths.map (fun l => (l.1, lengthPositive)) ++
    (if includeClaim then [(id, !claimNegative)] else [])

theorem exact_order (id : Nat) (hs : List Hyp) (rs : Roots) (lengths : List (Nat × Nat))
    (done : collect hs = some rs) :
    assemble (.accepted id) hs lengths = some
      (rs.reverse ++ lengths.map (fun l => (l.1, true)) ++ [(id, false)]) := by
  simp [assemble, readClaim, done, reverseHyps, lengthPositive, includeClaim, claimNegative]

theorem incomplete_refused (hs : List Hyp) (ls : List (Nat × Nat)) :
    assemble .unsupported hs ls = none ∧ assemble .failed hs ls = none := by
  simp [assemble, readClaim, wholeClaim]

theorem failed_refused (hs : List Hyp) (bad : ∃ p, (p,.failed) ∈ hs) : collect hs = none := by
  induction hs with
  | nil => simp at bad
  | cons h hs ih =>
    rcases h with ⟨p, status⟩
    obtain ⟨q, member⟩ := bad
    rcases List.mem_cons.mp member with eq | rest
    · cases eq; simp [collect,rejectFailure]
    · have tail := ih ⟨q,rest⟩
      cases status <;> simp [collect,rejectFailure,tail]

def HypMeans (m : Nat → Bool) : Hyp → Prop
  | (p,.accepted id) => p → m id = true
  | (_,_) => True

theorem collect_truth (m : Nat → Bool) (hs : List Hyp) (rs : Roots)
    (done : collect hs = some rs) (typed : ∀ h ∈ hs, HypMeans m h)
    (hold : ∀ h ∈ hs, h.1) : ∀ r ∈ rs, m r.1 = r.2 := by
  induction hs generalizing rs with
  | nil => simp [collect] at done; subst rs; simp
  | cons h hs ih =>
    have ht := fun h (mem : h ∈ hs) => typed h (List.mem_cons_of_mem _ mem)
    have hh := fun h (mem : h ∈ hs) => hold h (List.mem_cons_of_mem _ mem)
    obtain ⟨p,s⟩ := h
    cases s with
    | unsupported => exact ih rs done ht hh
    | failed => simp [collect,rejectFailure] at done
    | accepted id =>
      cases tail : collect hs with
      | none => simp [collect,tail] at done
      | some ts =>
        simp [collect,tail,hypPositive] at done
        subst rs
        intro r mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact typed (p,.accepted id) (by simp) (hold (p,.accepted id) (by simp))
        · exact ih ts tail ht hh r mem

def ClaimMeans (m : Nat → Bool) (p : Prop) : Result → Prop
  | .accepted id => (m id = true ↔ p)
  | _ => True

theorem counterexample_roots (m : Nat → Bool) (p : Prop) (c : Result)
    (hs : List Hyp) (ls : List (Nat × Nat)) (rs : Roots) (done : assemble c hs ls = some rs)
    (claim : ClaimMeans m p c) (absent : ¬p) (typed : ∀ h ∈ hs, HypMeans m h)
    (hold : ∀ h ∈ hs, h.1)
    (lengths : ∀ l ∈ ls, m l.1 = decide (0 ≤ (l.2 : Int))) :
    ∀ id sign, (id,sign) ∈ rs → m id = sign := by
  cases c with
  | unsupported => rw [(incomplete_refused _ _).1] at done; contradiction
  | failed => rw [(incomplete_refused _ _).2] at done; contradiction
  | accepted id =>
    have neg : m id = false := by
      cases eq : m id with
      | false => rfl
      | true => exact False.elim (absent (claim.mp eq))
    cases kept : collect hs with
    | none => simp [assemble, readClaim, kept] at done
    | some hsRoots =>
      rw [exact_order _ _ _ _ kept] at done
      injection done with same
      subst rs
      intro i sign mem
      rcases List.mem_append.mp mem with leading | terminal
      · rcases List.mem_append.mp leading with mem | mem
        · exact collect_truth m hs hsRoots kept typed hold _ (List.mem_reverse.mp mem)
        · obtain ⟨l,origin,eq⟩ := List.mem_map.mp mem
          cases eq; simpa using lengths l origin
      · have eq := List.mem_singleton.mp terminal
        cases eq; exact neg

/-- Ordinary storage order in expand_with_cuts is dense starting at one;
the output puts the constant first and keeps the selected binder columns. -/
def projected (cols : List Nat) (r : Row) : Row := Prefix.rowOf (r 0 :: cols.map r)
def sentinel : Row := fun j => if j = 0 then -1 else 0
def finish (cols : List Nat) (raw : Branches) : Branches :=
  (if raw.isEmpty then [[sentinel]] else raw).map (List.map (projected cols))

private theorem dense_dot (r v : Row) (start n : Nat) :
    dot r start ((List.range' start n).map v) = Prefix.total r v (List.range' start n) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    simp [List.range'_succ, dot, Prefix.total, ih]

theorem compact_value (r v : Row) (n : Nat) (keep : Nat → Bool) (cols : List Nat)
    (order : cols.Perm ((List.range' 1 n).filter keep))
    (zeros : ∀ c ∈ List.range' 1 n, keep c = false → r c = 0) :
    value (projected cols r) (cols.map v) = value r ((List.range' 1 n).map v) := by
  rw [projected, Prefix.serialize_value, value, dense_dot, Prefix.permuted_value r v _ _ order,
      Prefix.omitted_zeros r v keep _ zeros]

def Refutes (xs : List Int) (out : Branches) := ∀ b ∈ out, ¬ Passes xs b

theorem certified_refutes (xs : List Int) (out : Branches)
    (checked : ∀ b ∈ out, ∃ w, certifies b w xs.length = true) : Refutes xs out := by
  intro b mem
  obtain ⟨w,ok⟩ := checked b mem
  exact certifies_sound b w xs ok

/-- Arbitrarily many source premises may be retained or silently omitted.
An accepted certificate for every terminal matrix implies the full source
claim for any valuation satisfying every original source premise. -/
theorem checked_claim (m : Nat → Bool) (p : Prop) (c : Result) (hs : List Hyp)
    (ls : List (Nat × Nat)) (rs : Roots) (plan : Prefix.Plan Nat)
    (storage : Row) (n : Nat) (keep : Nat → Bool) (cols : List Nat) (raw : Branches)
    (built : assemble c hs ls = some rs)
    (claim : ClaimMeans m p c) (typed : ∀ h ∈ hs, HypMeans m h) (hold : ∀ h ∈ hs, h.1)
    (lengths : ∀ l ∈ ls, m l.1 = decide (0 ≤ (l.2 : Int)))
    (model : Prefix.Interprets m ((List.range' 1 n).map storage) plan)
    (done : Prefix.expansion rs plan = some raw)
    (order : cols.Perm ((List.range' 1 n).filter keep))
    (zeros : ∀ b ∈ raw, ∀ r ∈ b, ∀ j ∈ List.range' 1 n, keep j = false → r j = 0)
    (checked : Refutes (cols.map storage) (finish cols raw)) : p := by
  apply Classical.byContradiction
  intro absent
  have facts := counterexample_roots m p c hs ls rs built claim absent typed hold lengths
  obtain ⟨b,mem,passes⟩ := Prefix.from_roots rs plan _ m raw facts model done
  have nonempty : raw.isEmpty = false := by cases raw <;> simp_all
  have projects : b.map (projected cols) ∈ finish cols raw := by
    simp only [finish,nonempty,Bool.false_eq_true,↓reduceIte]
    exact List.mem_map.mpr ⟨b,mem,rfl⟩
  apply checked _ projects
  intro r hr
  obtain ⟨old,inRaw,rfl⟩ := List.mem_map.mp hr
  rw [compact_value old storage n keep cols order (zeros b mem old inRaw)]
  exact passes old inRaw

def finishResult (cols : List Nat) : Option Branches → Option Branches
  | some rows => some (finish cols rows)
  | none => if rejectExpansionFailure then none else some (finish cols [])

theorem expansion_failure (cols : List Nat) : finishResult cols none = none := by rfl

/-- Bounded preflight and type-checking errors can only refuse. This composes
the substantive successful path from the original complete claim to the
weights checked for every actual output branch, including empty expansion. -/
def translate (c : Result) (hs : List Hyp) (ls : List (Nat × Nat)) (plan : Prefix.Plan Nat)
    (cols : List Nat) : Option Branches := do
  let rs ← assemble c hs ls
  finishResult cols (Prefix.expansion rs plan)

theorem translated_claim (m : Nat → Bool) (p : Prop) (c : Result) (hs : List Hyp)
    (ls : List (Nat × Nat)) (plan : Prefix.Plan Nat)
    (storage : Row) (n : Nat) (keep : Nat → Bool) (cols : List Nat) (out : Branches)
    (claim : ClaimMeans m p c) (typed : ∀ h ∈ hs, HypMeans m h) (hold : ∀ h ∈ hs, h.1)
    (lengths : ∀ l ∈ ls, m l.1 = decide (0 ≤ (l.2 : Int)))
    (model : Prefix.Interprets m ((List.range' 1 n).map storage) plan)
    (order : cols.Perm ((List.range' 1 n).filter keep))
    (zeros : ∀ rs raw, assemble c hs ls = some rs → Prefix.expansion rs plan = some raw →
      ∀ b ∈ raw, ∀ r ∈ b, ∀ j ∈ List.range' 1 n, keep j = false → r j = 0)
    (done : translate c hs ls plan cols = some out)
    (checked : Refutes (cols.map storage) out) : p := by
  cases assembled : assemble c hs ls with
  | none => simp [translate,assembled] at done
  | some rs =>
    cases expanded : Prefix.expansion rs plan with
    | none => simp [translate,assembled,expanded,expansion_failure] at done
    | some raw =>
      simp [translate,assembled,expanded,finishResult] at done
      subst out
      exact checked_claim m p c hs ls rs plan storage n keep cols raw assembled claim
        typed hold lengths model expanded order (zeros rs raw assembled expanded) checked

/-- At arity zero the sentinel actually has an accepting unit weight.
A failed expansion must therefore propagate failure before sentinel creation,
even on the well-sorted empty context with an explicitly false proposition. -/
theorem failed_plan_control :
    translate (.accepted 0) [] [] .fail [] = none ∧
    certifies [projected [] sentinel] [1] 0 = true := by
  exact ⟨rfl, rfl⟩

end NativeProof.TranslateRoots
