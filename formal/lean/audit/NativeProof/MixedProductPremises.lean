import audit.NativeProof.MixedGoal
import audit.NativeProof.MixedVisitLimits
import audit.NativeProof.ScopedPremises

namespace NativeProof.MixedProductPremises
open BinderRead BinderTrace MixedLogic TranslateRoots

/-- The outer comparison evaluates its left operand first. If this is a
product, both factors are visited before integer dispatch inspects their rows. -/
def factors : MixedGoal.Formula → Option (MixedInteger.Expr × MixedInteger.Expr)
  | .input (.comparison _ (.bin .mul a b) _) => some (a,b)
  | _ => none

/-- A nonzero variable coefficient on each side is the Rust nonlinear-product
exit. The right operand of the enclosing comparison has not been visited. -/
def nonlinear (bound : MixedInteger.Decls) (cap : Nat) (p : MixedGoal.Formula) (s : State) :
    Option State := do
  let (a,b) ← factors p
  let (mid,left) ← MixedInteger.compile bound cap (fun _ => none) s a
  let (out,right) ← MixedInteger.compile bound cap (fun _ => none) mid b
  if left.tail.all (· == 0) || right.tail.all (· == 0) then none else some out

def visit (bound : MixedInteger.Decls) (cap : Nat) (p : MixedGoal.Formula) (s : State) :
    Option (State × TranslateRoots.Result) :=
  match nonlinear bound cap p s with
  | some out => some (out,.unsupported)
  | none => (MixedScalar.run bound cap p s).map (fun (out,i) => (out,.accepted i))

theorem product_omitted (op : MixedCompare.Op) (a b c : MixedInteger.Expr)
    (first : MixedInteger.compile bound cap (fun _ => none) s a = some (mid,left))
    (second : MixedInteger.compile bound cap (fun _ => none) mid b = some (out,right))
    (lhs : left.tail.all (· == 0) = false) (rhs : right.tail.all (· == 0) = false) :
    visit bound cap (.input (.comparison op (.bin .mul a b) c)) s = some (out,.unsupported) := by
  simp only [visit,nonlinear,factors,bind,Option.bind_some,first,second,lhs,rhs]
  rfl

private theorem visited (bound : MixedInteger.Decls) (cap n : Nat) (rho : Nat → Source α)
    (decl : Declarations bound n rho) (p : MixedGoal.Formula) (s out : State) (st : TranslateRoots.Result)
    (inv : Invariant n cap rho s) (ok : visit bound cap p s = some (out,st)) :
    Invariant n cap rho out ∧ Advance s out ∧
    ∀ i, st = .accepted i → ValueAt out rho i (MixedScalar.source bound rho p) := by
  cases omitted : nonlinear bound cap p s with
  | some last =>
    cases show some (last,TranslateRoots.Result.unsupported) = some (out,st) by
      simpa only [visit,omitted] using ok
    simp only [nonlinear,bind,Option.bind_eq_some_iff] at omitted
    obtain ⟨⟨a,b⟩,_,⟨mid,left⟩,first,⟨last,right⟩,second,rest⟩ := omitted
    split at rest
    · contradiction
    cases rest
    have lhs := MixedInteger.compile_sound a n cap rho bound decl s mid _ (MixedScalar.numbers bound rho)
      inv (MixedInteger.empty_scope ..) first
    have rhs := MixedInteger.compile_sound b n cap rho bound decl mid _ _ (MixedScalar.numbers bound rho)
      lhs.inv (MixedInteger.empty_scope ..) second
    exact ⟨rhs.inv,MixedScalar.from_growth (lhs.growth.trans rhs.growth),by simp⟩
  | none =>
    simp only [visit,omitted,Option.map_eq_some_iff] at ok
    obtain ⟨⟨last,i⟩,first,eq⟩ := ok
    cases eq
    have actual := MixedScalar.run_sound bound cap rho decl p s last i inv first
    exact ⟨actual.invariant,actual.advance,fun j eq => by cases eq; exact actual.valueAt⟩

def scan (bound : MixedInteger.Decls) (cap : Nat) :
    List MixedGoal.Formula → State → Option (State × List TranslateRoots.Result)
  | [], s => some (s,[])
  | p::ps, s => do
    let (mid,st) ← visit bound cap p s
    let (out,rest) ← scan bound cap ps mid
    return (out,st::rest)

theorem resumed (first : visit bound cap p s = some (mid,.unsupported)) :
    scan bound cap (p::ps) s =
      (scan bound cap ps mid).map (fun (out,rest) => (out,.unsupported::rest)) := by
  simp [scan,first]
  cases scan bound cap ps mid <;> rfl

/-- Values at roots included in the goal come from source premises. A skipped
product has no root, so its source value places no restriction on the proof. -/
theorem scanned (bound : MixedInteger.Decls) (cap n : Nat) (rho : Nat → Source α)
    (decl : Declarations bound n rho) (ps : List MixedGoal.Formula) (s out : State)
    (sts : List TranslateRoots.Result) (inv : Invariant n cap rho s)
    (ran : scan bound cap ps s = some (out,sts)) :
    Invariant n cap rho out ∧ Advance s out ∧
    ∀ i, .accepted i ∈ sts → ∃ p ∈ ps, ValueAt out rho i (MixedScalar.source bound rho p) := by
  induction ps generalizing s out sts with
  | nil => cases ran; exact ⟨inv,.refl _,by simp⟩
  | cons p ps ih =>
    simp only [scan,bind,Option.bind_eq_some_iff] at ran
    obtain ⟨⟨mid,st⟩,first,⟨last,more⟩,rest,eq⟩ := ran
    cases eq
    obtain ⟨midOK,growth,meaning⟩ := visited bound cap n rho decl p s mid st inv first
    obtain ⟨valid,later,roots⟩ := ih mid last more midOK rest
    refine ⟨valid,growth.trans later,?_⟩
    intro i mem
    rcases List.mem_cons.mp mem with hit | other
    · exact ⟨p,List.mem_cons_self,later.lift (meaning i hit.symm)⟩
    · obtain ⟨q,hq,v⟩ := roots i other
      exact ⟨q,List.mem_cons_of_mem p hq,v⟩

/-- Each returned status corresponds to one source hypothesis in order. -/
theorem scan_count (ps : List MixedGoal.Formula) (s out : State) (sts : List TranslateRoots.Result)
    (ok : scan bound cap ps s = some (out,sts)) : sts.length = ps.length := by
  induction ps generalizing s out sts with
  | nil => cases ok; rfl
  | cons p ps ih =>
    simp only [scan,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨mid,st⟩,_,⟨last,more⟩,rest,eq⟩ := ok
    cases eq
    simp [ih mid last more rest]

/-- A nonlinear product stops after its second factor. The comparison's
other operand contributes neither reads nor attempts against the visit budget. -/
def premiseVisits (p : MixedGoal.Formula) (st : TranslateRoots.Result) : List Nat :=
  match st, factors p with
  | .unsupported, some (a,b) => 0 :: 1 :: (MixedVisitLimits.integer 2 a ++ MixedVisitLimits.integer 2 b)
  | _, _ => MixedVisitLimits.scalar 0 p

def visits (claim : MixedGoal.Formula) (ps : List MixedGoal.Formula) (sts : List TranslateRoots.Result) :=
  MixedVisitLimits.scalar 0 claim ++ (ps.zip sts).flatMap (fun (p,st) => premiseVisits p st)

theorem omitted_visits (op : MixedCompare.Op) (a b c : MixedInteger.Expr) :
    premiseVisits (.input (.comparison op (.bin .mul a b) c)) .unsupported =
      0 :: 1 :: (MixedVisitLimits.integer 2 a ++ MixedVisitLimits.integer 2 b) := rfl

/-- The last four remaining visits suffice even for an arbitrarily deep
unvisited comparison operand. A subsequent root exceeds the shared limit. -/
theorem last_four_visits (other : MixedInteger.Expr) :
    let ds := premiseVisits (.input (.comparison .ge (.bin .mul (.var 1) (.var 2)) other)) .unsupported
    MixedVisitLimits.walk 4092 ds = some 4096 ∧ MixedVisitLimits.walk 4092 (ds ++ [0]) = none := by
  exact ⟨rfl,rfl⟩

def translate (n cap : Nat) (bound : MixedInteger.Decls) (claim : MixedGoal.Formula)
    (ps : List MixedGoal.Formula) (cuts : Scheduler.Cuts) (hints : Scheduler.Hints) (fuel : Nat) :
    Option (Nat × Branches) := do
  let (mid,i) ← MixedScalar.run bound cap claim (initial n cap)
  let (out,sts) ← scan bound cap ps mid
  let _ ← MixedVisitLimits.walk 0 (visits claim ps sts)
  let cols := ScopedColumns.columns out.used
  let .complete rows := Scheduler.lower (DirectEquality.graph out.arena) (.accepted i) (ScopedPremises.asHyps sts)
    (ScopedEquality.lengths out) cuts hints (out.width-1) fuel cols | none
  return (cols.length,rows)

theorem certified (n cap : Nat) (bound : MixedInteger.Decls) (claim : MixedGoal.Formula)
    (ps : List MixedGoal.Formula) (cuts : Scheduler.Cuts) (hints : Scheduler.Hints) (fuel w : Nat) (rows : Branches)
    (ran : translate n cap bound claim ps cuts hints fuel = some (w,rows))
    (k : DirectAffineGoal.Kernel) (accepted : DirectAffineGoal.Accepted k w rows)
    (rho : Nat → Source α) (decl : Declarations bound n rho)
    (holds : ∀ p ∈ ps, ∀ v, MixedScalar.source bound rho p = some v → v = true) :
    MixedScalar.source bound rho claim = some true := by
  cases first : MixedScalar.run bound cap claim (initial n cap) with
  | none => simp [translate,first] at ran
  | some pair =>
    obtain ⟨mid,i⟩ := pair
    cases rest : scan bound cap ps mid with
    | none => simp [translate,first,rest] at ran
    | some pair =>
      obtain ⟨out,sts⟩ := pair
      obtain ⟨count,room⟩ : ∃ k, MixedVisitLimits.walk 0 (visits claim ps sts) = some k := by
        cases room : MixedVisitLimits.walk 0 (visits claim ps sts) with
        | none => simp [translate,first,rest,room] at ran
        | some count => exact ⟨count,rfl⟩
      cases done : Scheduler.lower (DirectEquality.graph out.arena) (.accepted i) (ScopedPremises.asHyps sts)
        (ScopedEquality.lengths out) cuts hints (out.width-1) fuel (ScopedColumns.columns out.used) <;>
        simp [translate,first,rest,room,done] at ran
      obtain ⟨rfl,rfl⟩ := ran
      have cr := MixedScalar.run_sound bound cap rho decl claim _ mid i (empty_valid ..) first
      obtain ⟨inv,later,roots⟩ := scanned bound cap n rho decl ps mid out sts cr.invariant rest
      obtain ⟨m,truth,good⟩ := TracedSequenceEquality.graph_valuation out rho [] inv.arena
      have isClaim := later.lift cr.valueAt [] m truth
      apply ScopedColumns.checked out.used (words out rho []) (by simp [words]) _ (.accepted i) _
        (ScopedPremises.asHyps sts) (ScopedEquality.lengths out) cuts hints (out.width-1) fuel m _ good.values
        (by simp [ClaimMeans,isClaim]) _ _ _ done k accepted
      · intro h hh
        obtain ⟨st,mem,rfl⟩ := List.mem_map.mp hh
        cases st with
        | accepted j =>
          obtain ⟨p,member,atRoot⟩ := roots j mem
          exact fun _ => holds p member (m j) (atRoot [] m truth)
        | unsupported | failed => trivial
      · intro h hh
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hh
        trivial
      · intro entry found
        obtain ⟨j,mem,rfl⟩ := List.mem_map.mp found
        exact inv.lengths j mem [] m truth

end NativeProof.MixedProductPremises
