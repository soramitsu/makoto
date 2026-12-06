import audit.NativeProof.MixedGoal
import audit.NativeProof.ScopedPremises

namespace NativeProof.MixedPartial
open BinderRead BinderTrace MixedLogic TranslateRoots

/-- The left operand belongs to the mixed scalar fragment. The right may
complete with any carrier, hit an unsupported operation, or fail a type or scope check. -/
structure Conjunction where
  left : MixedGoal.Formula
  right : DirectLet.Expr

def finish (s : State) (i : Nat) : Except DirectLet.Error Val → State × TranslateRoots.Result
  | .ok (.prop j) => let (out,k) := combine .conj s i j; (out,.accepted k)
  | .error .unsupported => (s,.unsupported)
  | _ => (s,.failed)

def visit (bound : MixedInteger.Decls) (cap : Nat) (p : Conjunction) (s : State) :
    Option (State × TranslateRoots.Result) := do
  let (mid,i) ← MixedScalar.run bound cap p.left s
  let (out,result) := DirectLet.run bound cap (fun _ => none) mid p.right
  return finish out i result

theorem omitted (head : MixedScalar.run b cap p.left s = some (mid,i))
    (tail : DirectLet.run b cap (fun _ => none) mid p.right = (out,.error .unsupported)) :
    visit b cap p s = some (out,.unsupported) := by simp [visit,head,tail,finish]

theorem invalid (head : MixedScalar.run b cap p.left s = some (mid,i))
    (tail : DirectLet.run b cap (fun _ => none) mid p.right = (out,.error .invalid)) :
    visit b cap p s = some (out,.failed) := by simp [visit,head,tail,finish]

def SourceValue (bound : MixedInteger.Decls) (rho env : Nat → Source α) (p : Conjunction) (v : Bool) :=
  ∃ x y, MixedScalar.source bound rho p.left = some x ∧
    DirectLet.denote env p.right = some (.proposition y) ∧ v = (x && y)

def Nonfalse (bound : MixedInteger.Decls) (rho env : Nat → Source α) (p : Conjunction) :=
  ¬ SourceValue bound rho env p false

theorem visit_sound (bound : MixedInteger.Decls) (cap n : Nat) (rho env : Nat → Source α)
    (decl : Declarations bound n rho) (names : ∀ id pos ty, bound id = some (pos,ty) → env id = rho pos)
    (p : Conjunction) (s out : State) (st : TranslateRoots.Result)
    (inv : Invariant n cap rho s) (done : visit bound cap p s = some (out,st)) :
    Invariant n cap rho out ∧ Advance s out ∧
    ∀ i, st = .accepted i → ∀ tail m, Truth out rho tail m → SourceValue bound rho env p (m i) := by
  cases head : MixedScalar.run bound cap p.left s with
  | none => simp [visit,head] at done
  | some pair =>
    obtain ⟨mid,i⟩ := pair
    have left := MixedScalar.run_sound bound cap rho decl p.left s mid i inv head
    have ctx : DirectLet.LocalsOK rho env bound mid (fun _ => none) :=
      ⟨by simp,by simp,by simp,fun id pos t _ h => names id pos t h⟩
    have right := DirectLet.run_sound p.right bound cap n rho decl _ mid env left.invariant ctx
    cases run : DirectLet.run bound cap (fun _ => none) mid p.right with
    | mk last result =>
      rw [run] at right
      have later : Advance mid last := ⟨right.advance.appended,right.advance.retained⟩
      have progress := left.advance.trans later
      simp only [visit,head,run,bind,Option.bind_some,pure,Option.some.injEq] at done
      cases result with
      | error why =>
        cases why <;> cases done <;> exact ⟨right.continued,progress,by simp⟩
      | ok val =>
        cases val <;> try (cases done; exact ⟨right.continued,progress,by simp⟩)
        case prop j =>
          obtain ⟨x,hx,rep,tag,_⟩ := right.resultOK (.prop j) rfl
          cases x <;> simp [DirectLet.carrier,kind] at tag
          case proposition b =>
            have hj := valueAt_bound last rho j (some b) right.continued.arena
              (fun tail m truth => congrArg some (rep tail m truth).symm)
            obtain ⟨valid,final,_,val⟩ := combine_ok .conj last right.continued i j
              (later.nodes.range i left.bound) hj
            cases done
            refine ⟨valid,progress.trans final,?_⟩
            intro k hit tail m truth
            cases hit
            have hi := (later.trans final).lift left.valueAt tail m truth
            have hval : m j = b := rep _ _ (final.restrict rho tail m truth).choose_spec.2
            exact ⟨m i,b,hi,hx,by simpa [DirectFormula.interpretation,hval] using val tail m truth⟩

/-- Omission resumes on the post-operand state. An invalid hypothesis aborts
the whole goal before processing its later hypotheses. -/
def scan (bound : MixedInteger.Decls) (cap : Nat) :
    List Conjunction → State → Option (State × List TranslateRoots.Result)
  | [], s => some (s,[])
  | p :: ps, s => do
    let (mid,st) ← visit bound cap p s
    if st = .failed then none else
      let (out,rest) ← scan bound cap ps mid
      return (out,st :: rest)

theorem stops (first : visit bound cap p s = some (out,.failed)) :
    scan bound cap (p :: ps) s = none := by simp [scan,first]

theorem resumes (first : visit bound cap p s = some (out,.unsupported)) :
    scan bound cap (p :: ps) s =
      (scan bound cap ps out).map (fun (last,rest) => (last,.unsupported :: rest)) := by
  simp [scan,first]
  cases scan bound cap ps out <;> rfl

theorem scanned (bound : MixedInteger.Decls) (cap n : Nat) (rho env : Nat → Source α)
    (decl : Declarations bound n rho) (names : ∀ id pos ty, bound id = some (pos,ty) → env id = rho pos)
    (ps : List Conjunction) (s out : State) (sts : List TranslateRoots.Result) (inv : Invariant n cap rho s)
    (holds : ∀ p ∈ ps, Nonfalse bound rho env p) (ran : scan bound cap ps s = some (out,sts)) :
    Invariant n cap rho out ∧ Advance s out ∧
    ∀ i, .accepted i ∈ sts → ∀ tail m, Truth out rho tail m → m i = true := by
  induction ps generalizing s out sts with
  | nil => cases ran; exact ⟨inv,.refl _,by simp⟩
  | cons p ps ih =>
    cases first : visit bound cap p s with
    | none => simp [scan,first] at ran
    | some pair =>
      obtain ⟨mid,st⟩ := pair
      by_cases bad : st = .failed
      · simp [scan,first,bad] at ran
      cases rest : scan bound cap ps mid with
      | none => simp [scan,first,bad,rest] at ran
      | some pair =>
        obtain ⟨last,more⟩ := pair
        obtain ⟨rfl,rfl⟩ : last = out ∧ st :: more = sts := by simpa [scan,first,bad,rest] using ran
        obtain ⟨midOK,growth,root⟩ := visit_sound bound cap n rho env decl names p s mid st inv first
        obtain ⟨valid,later,others⟩ := ih mid last more midOK (fun q h => holds q (.tail _ h)) rest
        refine ⟨valid,growth.trans later,?_⟩
        intro i mem tail m truth
        rcases List.mem_cons.mp mem with head | subsequent
        · have v := root i head.symm _ m (later.restrict rho tail m truth).choose_spec.2
          cases isTrue : m i
          · exact False.elim (holds p List.mem_cons_self (isTrue ▸ v))
          · rfl
        · exact others i subsequent tail m truth

/-- Translate the claim and visit every hypothesis before projecting the actual
allocated columns and the length facts retained during successful and omitted visits. -/
def translate (n cap : Nat) (bound : MixedInteger.Decls) (claim : MixedGoal.Formula) (ps : List Conjunction)
    (cuts : Scheduler.Cuts) (hints : Scheduler.Hints) (fuel : Nat) : Option (Nat × Branches) := do
  let (mid,i) ← MixedScalar.run bound cap claim (initial n cap)
  let (out,sts) ← scan bound cap ps mid
  let cols := ScopedColumns.columns out.used
  let .complete rows := Scheduler.lower (DirectEquality.graph out.arena) (.accepted i) (ScopedPremises.asHyps sts)
    (ScopedEquality.lengths out) cuts hints (out.width-1) fuel cols | none
  return (cols.length,rows)

theorem certified (n cap : Nat) (bound : MixedInteger.Decls) (claim : MixedGoal.Formula)
    (ps : List Conjunction) (cuts : Scheduler.Cuts) (hints : Scheduler.Hints) (fuel w : Nat) (rows : Branches)
    (ran : translate n cap bound claim ps cuts hints fuel = some (w,rows))
    (k : DirectAffineGoal.Kernel) (accepted : DirectAffineGoal.Accepted k w rows)
    (rho env : Nat → Source α) (decl : Declarations bound n rho)
    (names : ∀ id pos ty, bound id = some (pos,ty) → env id = rho pos)
    (holds : ∀ p ∈ ps, Nonfalse bound rho env p) : MixedScalar.source bound rho claim = some true := by
  cases head : MixedScalar.run bound cap claim (initial n cap) with
  | none => simp [translate,head] at ran
  | some pair =>
    obtain ⟨mid,i⟩ := pair
    cases scanEq : scan bound cap ps mid with
    | none => simp [translate,head,scanEq] at ran
    | some pair =>
      obtain ⟨out,sts⟩ := pair
      cases done : Scheduler.lower (DirectEquality.graph out.arena) (.accepted i) (ScopedPremises.asHyps sts)
        (ScopedEquality.lengths out) cuts hints (out.width-1) fuel (ScopedColumns.columns out.used) <;>
          simp [translate,head,scanEq,done] at ran
      obtain ⟨rfl,rfl⟩ := ran
      have left := MixedScalar.run_sound bound cap rho decl claim _ mid i (empty_valid ..) head
      obtain ⟨inv,later,roots⟩ := scanned bound cap n rho env decl names ps mid out sts left.invariant holds scanEq
      obtain ⟨m,truth,good⟩ := TracedSequenceEquality.graph_valuation out rho [] inv.arena
      have isClaim := later.lift left.valueAt [] m truth
      apply ScopedColumns.checked out.used (words out rho []) (by simp [words]) _ (.accepted i) _
        (ScopedPremises.asHyps sts) (ScopedEquality.lengths out) cuts hints (out.width-1) fuel m _ good.values
        (by simp [ClaimMeans,isClaim]) _ _ _ done k accepted
      · intro h hh
        obtain ⟨st,mem,rfl⟩ := List.mem_map.mp hh
        cases st with
        | accepted j => exact fun _ => roots j mem [] m truth
        | unsupported | failed => trivial
      · intro h hh
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hh
        trivial
      · intro entry found
        obtain ⟨j,mem,rfl⟩ := List.mem_map.mp found
        exact inv.lengths j mem [] m truth

end NativeProof.MixedPartial
