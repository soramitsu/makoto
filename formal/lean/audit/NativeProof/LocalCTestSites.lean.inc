import LocalCTestSafety

/-!
The four local_limit tests use the generated vector ABI. A pointer
variable occupies eight bytes, length is at offset eight, and capacity
at sixteen. Guard 7 selects an option tag at offset eight inside the
success arm of the result union. It must not load this byte on error.
Guards 7 and 9 enclose new probes. Their entire test is additional.
-/
namespace NativeProof.LocalCTest
open LocalCFrame (Visible Memory covered window initialized)
open LocalCEvaluation (Tree Policy Files Ready Inserts)

-- a is the primary local or vector pointer slot. b is the address
-- of r at guard 7, v1 at limit 31 and at at limit 32.
def siteTest (site a b : Nat) : Option Test :=
  let len := Scalar.field a 8 8
  let cap := Scalar.field a 16 8
  let index := Scalar.load b 8
  match site with
  | 1 => some (.guard 1 (.truth (.load a 8)))
  | 2 => some (.guard 2 (.truth (.load a 1)))
  | 3 => some (.guard 3 (.truth (.load a 1)))
  | 4 => some (.guard 4 (.truth (.load a 1)))
  | 5 => some (.guard 5 (.eq (.load a 4) (.lit 1)))
  | 6 => some (.guard 6 (.truth (.load a 1)))
  | 7 => some (.guard 7 (.both (.neg (.truth (.load a 4))) (.truth (.load (b+8) 1))))
  | 8 => some (.guard 8 (.neg (.truth (.load a 4))))
  | 9 => some (.guard 9 (.truth (.load a 1)))
  | 10 => some (.guard 10 (.neg (.truth (.load a 8))))
  | 11 => some (.guard 11 (.truth (.load a 4)))
  | 28 => some (.limit 28 len cap (.ge len cap))
  | 31 => some (.limit 31 index len (.lt index len))
  | 32 => some (.limit 32 index len (.ge index len))
  | 41 => some (.limit 41 cap (.lit 0) (.truth cap))
  | _ => none

def hasWord (v : Visible) (m : Memory) (a n : Nat) := ∃ x, word v m a n = some x

def ValidSite (v : Visible) (m : Memory) (site a b : Nat) : Prop :=
  match site with
  | 1 | 10 => hasWord v m a 8
  | 2 | 3 | 4 | 6 | 9 => hasWord v m a 1
  | 5 | 8 | 11 => hasWord v m a 4
  | 7 => ∃ err, word v m a 4 = some err ∧ (err = 0 → hasWord v m (b+8) 1)
  | 28 => ∃ p, word v m a 8 = some p ∧ hasWord v m (p+8) 8 ∧ hasWord v m (p+16) 8
  | 31 | 32 => ∃ p, word v m a 8 = some p ∧ hasWord v m b 8 ∧ hasWord v m (p+8) 8
  | 41 => ∃ p, word v m a 8 = some p ∧ hasWord v m (p+16) 8
  | _ => False

def additional (site : Nat) : Bool := site == 7 || site == 9

variable {v : Visible} {m : Memory} {site a b : Nat} {t : Test}

theorem siteSafe (known : siteTest site a b = some t) (ok : ValidSite v m site a b) :
    Safe v m t := by
  unfold siteTest at known
  dsimp only at known
  split at known <;> try contradiction
  all_goals cases known
  all_goals simp only [ValidSite, hasWord] at ok
  all_goals try
    obtain ⟨_, good⟩ := ok
    simp [Safe, result, operand, good]
    done
  · obtain ⟨err, got, onSuccess⟩ := ok
    by_cases fail : err = 0
    · obtain ⟨tag, live⟩ := onSuccess fail
      simp [Safe, result, operand, got, fail, live]
    · simp [Safe, result, operand, got, fail]
  all_goals try
    obtain ⟨p, slot, ⟨_, first⟩, ⟨_, second⟩⟩ := ok
    simp [Safe, result, operand, slot, first, second]
    done
  all_goals try
    obtain ⟨x, good⟩ := ok
    exact ⟨!(x != 0), by simp only [result, operand, good]; rfl⟩
  · obtain ⟨p, slot, _, cap⟩ := ok
    simp [Safe, result, operand, slot, cap]

variable {α β : Type}

-- Evaluate the complete test as an observer operand at inserted sites.
def Read.extra : Read α → Read α
  | .done x => .done x
  | .fail => .fail
  | .load _ p n k => .load .probe p n (fun bs => (k bs).extra)

theorem Read.extra_insert (r : Read α) {raw : Tree β} {k : α → Tree β}
    (branches : ∀ x, Inserts v raw (k x)) :
    Inserts v raw (r.extra.emit v k) := by
  induction r with
  | done => exact branches _
  | fail => exact .stop
  | load _ _ _ _ ih =>
    simp only [Read.extra, Read.emit]
    split
    · exact .probe rfl fun _ => ih _
    · exact .stop

theorem Read.extra_ready {r : Read α} {x : α} {k : α → Tree β} {p : Policy} {f : Files}
    (got : r.val v m = some x) (rest : Ready p (k x) m f) :
    Ready p (r.extra.emit v k) m f := by
  induction r with
  | done =>
    simp [Read.val] at got
    subst x
    exact rest
  | fail => contradiction
  | load _ addr n next ih =>
    obtain ⟨bs, read, tail⟩ := Option.bind_eq_some_iff.mp got
    unfold bytes at read
    split at read
    · rename_i valid
      obtain ⟨visible, live⟩ := Bool.and_eq_true_iff.mp valid
      cases read
      let action := LocalCFrame.Action.load addr n
      let e := LocalCFrame.plan action (window m ⟨addr,n⟩)
      have step : LocalCFrame.evaluate m action = some e := by
        simp [action, e, LocalCFrame.evaluate, LocalCFrame.source, LocalCFrame.target,
          LocalCFrame.legal, LocalCFrame.plan, live]
        simp [window]
      have same : LocalCFrame.install m action e = m := by
        funext i
        simp [LocalCFrame.install, action, LocalCFrame.inside, LocalCFrame.target]
      simp only [Read.extra, Read.emit, visible, ↓reduceIte, Ready]
      refine ⟨e, step, ?_⟩
      change Ready p ((next e.reads).extra.emit v k) (LocalCFrame.install m action e) f
      rw [same]
      exact ih _ tail
    · contradiction

def extraTest (v : Visible) (o : Order) (t : Test) :=
  (generate o t).extra.emit v fun _ => Tree.done ()

theorem siteDecision (p : Policy) (f : Files) (o : Order)
    (known : siteTest site a b = some t) (ok : ValidSite v m site a b) :
    if additional site then
      Inserts v (.done ()) (extraTest v o t) ∧ Ready p (extraTest v o t) m f
    else Inserts v (run v o (erase t)) (run v o t) ∧ Ready p (run v o t) m f := by
  have valid := siteSafe known ok
  split
  · obtain ⟨answer, got⟩ := valid
    exact ⟨Read.extra_insert _ (fun _ => .done),
      Read.extra_ready ((val_generate o t).trans got) True.intro⟩
  · exact ⟨insertion .., safety p f o valid⟩

run_cmd do
  checkNativeProofAxioms ``siteSafe
  checkNativeProofAxioms ``Read.extra_insert
  checkNativeProofAxioms ``Read.extra_ready
  checkNativeProofAxioms ``siteDecision

end NativeProof.LocalCTest
