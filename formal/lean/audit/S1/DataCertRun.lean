import DataCertGoal
import DataGoalSound
import audit.NativeProof.MixedReceipt
import audit.NativeProof.EvidenceRoundtrip

/-! Accepted certificate bytes make an obligation valid, and valid obligations
    make a run correct. A certificate here has the selector `direct`. Every
    other obligation needs a Lean proof of its validity. -/
namespace Makoto.S1.Raw.Full.Goal.Cert
open Schema NativeProof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable [Meaning]

abbrev Bytes := EvidenceReplay.Bytes

/-- Certificate bytes with the choices of the replay. No theorem trusts one of
    them. A wrong choice only makes the replay fail. -/
structure Certificate where
  /-- The raw identity of each variable. -/
  ids : Nat → Nat := id
  /-- The hypotheses to use, by position. The checker reads only linear ones. -/
  keep : Nat → Bool := fun _ => true
  hints : Scheduler.Hints := ⟨fun _ => false,fun _ _ => false,fun _ => false⟩
  depth : Nat := 32
  fuel : Nat := 256
  kernelFuel : Nat := 2048
  expected : EvidenceReplay.Expected
  bytes : Bytes

variable (k : DirectAffineGoal.Kernel)

/-- The replay of the audited checker on the matrices of the question. -/
def Certificate.replay (c : Certificate) (q : Question) : Option Unit :=
  MixedReceipt.replaySource q.decls q.claim q.premises c.depth c.hints c.fuel k c.kernelFuel EvidenceRead.read
    c.expected c.bytes

/-- The obligation has a question, and the checker accepts the bytes for it. -/
def Certificate.covers (c : Certificate) (g : Obligation) : Bool :=
  match question c.ids c.keep c.depth g with
  | some q => decide (c.replay k q = some ())
  | none => false

variable {k} {p : Program} {f : Func} {fid : Nat} {args : List Value} {b : Budget} {n : Nat} {gs : List Obligation}
  {bytes : List UInt8}

/-- An accepted question holds. -/
theorem replayed {c : Certificate} {q : Question} (ok : c.replay k q = some ()) : q.Holds c.depth :=
  fun rho typed hyps => MixedReceipt.checked_bytes _ _ _ _ _ _ k _ _ _ _ ok rho typed hyps

/-- A certificate that covers an obligation makes it valid. -/
theorem certified {c : Certificate} {g : Obligation} (ok : c.covers k g = true) : g.Valid p := by
  unfold Certificate.covers at ok
  split at ok
  · rename_i q made
    exact transfers made (replayed (of_decide_eq_true ok))
  · contradiction

/-- Why an obligation is valid: certificate bytes or a proof in Lean. -/
inductive Settled (k : DirectAffineGoal.Kernel) (p : Program) (g : Obligation) : Prop where
  | certificate (c : Certificate) (ok : c.covers k g = true)
  | proof (valid : g.Valid p)

theorem Settled.valid {g : Obligation} (h : Settled k p g) : g.Valid p := by
  cases h with
  | certificate c ok => exact certified ok
  | proof valid => exact valid

/-- One certificate for each obligation, in order. -/
def coversAll (k : DirectAffineGoal.Kernel) : List Certificate → List Obligation → Bool
  | [],[] => true
  | c::cs,g::gs => c.covers k g && coversAll k cs gs
  | _,_ => false

theorem settledAll {cs : List Certificate} (ok : coversAll k cs gs = true) : ∀ g ∈ gs, Settled k p g := by
  induction gs generalizing cs with
  | nil => simp
  | cons g gs ih =>
    cases cs with
    | nil => cases ok
    | cons c cs =>
      simp only [coversAll,Bool.and_eq_true] at ok
      intro x inside
      rcases List.mem_cons.mp inside with rfl | inside
      · exact .certificate c ok.1
      · exact ih ok.2 x inside

/-! Runs. -/

/-- Package bytes, accepted by the static checker, and accepted certificates
    for every obligation outside the class `termination`: each run returns with
    its postconditions or exhausts its budget. -/
theorem certifiedRun {code : Block} (read : decode bytes = some p) (ok : Static.accepts p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (made : goals p f = some gs)
    (settled : ∀ g ∈ gs, g.cls ≠ .termination → Settled k p g)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    (∃ out, entry bytes fid args b n = .success out ∧ Promises p f args out.memory out.value ∧ Ensures p fid args b n out) ∨
      ∃ i ticks, entry bytes fid args b n = .rejected .limit i ticks :=
  fromBytes read ok index body made (fun g inside kind => (settled g inside kind).valid) good pre

/-- The same from a list of certificates alone. Every premise about the program
    and its evidence is the result of a function. -/
theorem certificatesRun {code : Block} {cs : List Certificate} (read : decode bytes = some p)
    (ok : Static.accepts p = true) (index : p.fns[fid]? = some f) (body : f.body = some code)
    (made : goals p f = some gs) (covered : coversAll k cs gs = true)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    (∃ out, entry bytes fid args b n = .success out ∧ Promises p f args out.memory out.value ∧ Ensures p fid args b n out) ∨
      ∃ i ticks, entry bytes fid args b n = .rejected .limit i ticks :=
  certifiedRun read ok index body made (fun g inside _ => settledAll covered g inside) good pre

/-- With every obligation settled and no permission to diverge, each run with
    enough steps returns with its postconditions. -/
theorem certifiedTotal {code : Block} (read : decode bytes = some p) (ok : Static.accepts p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (made : goals p f = some gs)
    (settled : ∀ g ∈ gs, Settled k p g) (finite : f.mayDiverge = false)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    ∃ steps, ∀ b : Budget, 0 < b.depth → steps ≤ b.steps → ∀ n, rank b (⟨Raw.start machine fid code,[],0⟩ : Config Window) < n →
      ∃ out, entry bytes fid args b n = .success out ∧ Promises p f args out.memory out.value ∧ Ensures p fid args b n out :=
  total read ok index body made (fun g inside => (settled g inside).valid) finite good pre

/-- The same from a list of certificates alone. -/
theorem certificatesTotal {code : Block} {cs : List Certificate} (read : decode bytes = some p)
    (ok : Static.accepts p = true) (index : p.fns[fid]? = some f) (body : f.body = some code)
    (made : goals p f = some gs) (covered : coversAll k cs gs = true) (finite : f.mayDiverge = false)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    ∃ steps, ∀ b : Budget, 0 < b.depth → steps ≤ b.steps → ∀ n, rank b (⟨Raw.start machine fid code,[],0⟩ : Config Window) < n →
      ∃ out, entry bytes fid args b n = .success out ∧ Promises p f args out.memory out.value ∧ Ensures p fid args b n out :=
  certifiedTotal read ok index body made (settledAll covered) finite good pre

/-! Forms on which the two languages differ. The translation refuses them. -/

/-- An equality of two formulas compares no truth values in the language of
    obligations. For the checker it does. -/
theorem eqDiffers : (Term.bin .eq (.prop true) (.prop false)).holds p (fun _ => .unit) ∧
    raws 2 (.infixOp .eq (.prop true) (.prop false)) (fun _ => none) = some (.p false) ∧
    ∀ d, term [] id d (.bin .eq (.prop true) (.prop false)) = none := by
  refine ⟨rfl,rfl,fun d => ?_⟩
  match d with
  | 0 | 1 => rfl
  | _+2 => rfl

/-- A conditional formula is false in the language of obligations. -/
theorem iteDiffers : ¬(Term.ite (.prop true) (.prop true) (.prop true)).holds p (fun _ => .unit) ∧
    raws 2 (.ite .ordinary (.prop true) (.prop true) (.prop true)) (fun _ => none) = some (.p true) ∧
    ∀ d, term [] id d (.ite (.prop true) (.prop true) (.prop true)) = none := by
  refine ⟨id,rfl,fun d => ?_⟩
  match d with
  | 0 | 1 => rfl
  | _+2 => rfl

/-- A binder of type `Unit` has a value here and none for the checker. -/
theorem unitDiffers : (Term.bin .eq (.var (.free 0 .Unit)) (.node .Unit .unit .nil)).holds p (fun _ => .unit) ∧
    raws 2 (.infixOp .eq (.var 0) .unit) (MixedGoal.sourceEnv [(0,.other)] (fun _ => (.num 0 : BinderRead.Source Unit)))
      ≠ some (.p true) ∧
    ∀ d, term [⟨0,.Unit,.result⟩] id d (.bin .eq (.var (.free 0 .Unit)) (.node .Unit .unit .nil)) = none := by
  refine ⟨rfl,by decide +kernel,fun d => ?_⟩
  match d with
  | 0 | 1 => rfl
  | _+2 => rfl

/-- A literal that does not fit in a signed integer of 128 bits has no raw value. -/
theorem wideDiffers : (Term.bin .eq (.int (2^127)) (.int (2^127))).holds p (fun _ => .unit) ∧
    raws 2 (.infixOp .eq (.int (2^127)) (.int (2^127))) (fun _ => none) = none ∧
    ∀ d, term [] id d (.bin .eq (.int (2^127)) (.int (2^127))) = none := by
  refine ⟨rfl,by decide +kernel,fun d => ?_⟩
  match d with
  | 0 | 1 => rfl
  | _+2 => rfl

#print axioms certified
#print axioms certifiedRun
#print axioms certifiedTotal
#print axioms certificatesRun
#print axioms certificatesTotal
#print axioms wideDiffers
end Makoto.S1.Raw.Full.Goal.Cert
