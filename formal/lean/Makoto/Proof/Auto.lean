import Lean
import Makoto.Proof.Seq
import Makoto.Proof.Word

/-! Ukehi's producer-side portfolio. Only the resulting proofs are exported. -/

namespace Makoto.Proof.Portfolio

open Lean Meta Elab Tactic

private def termLimit := 64
private def tupleLimit := 1024
private def instanceLimit := 2048
private def depthLimit := 128

private abbrev Pool := Array (Expr × Expr)

private def insertTerm (pool : Pool) (e : Expr) : MetaM Pool := do
  if pool.any (·.1 == e) then return pool
  if pool.size == termLimit then throwError "ground term limit exceeded"
  return pool.push (e, ← inferType e)

-- Open binders only to type-check their subterms. A variable introduced by this
-- traversal is never eligible as a ground term in the original proof context.
private def collect (ctx : LocalContext) (fuel : Nat) (e : Expr) (pool : Pool) : MetaM Pool := do
  let fuel + 1 := fuel | throwError "ground term traversal depth exceeded"
  if e.hasMVar || e.hasLooseBVars then return pool
  let prop ← isProp e
  if !prop && (← isType e) then return pool
  if !prop && (← isProof e) then return pool
  let mut pool := pool
  if !prop && !e.hasAnyFVar (fun f => !ctx.contains f) then pool ← insertTerm pool e
  match e with
  | .app .. =>
    let args := e.getAppArgs
    let info ← getFunInfoNArgs e.getAppFn args.size
    for i in [:args.size] do
      let some p := info.paramInfo[i]? | continue
      unless p.isProp || p.isInstance do
        pool ← collect ctx fuel args[i]! pool
    return pool
  | .forallE n dom body bi | .lam n dom body bi =>
    pool ← collect ctx fuel dom pool
    withLocalDecl n bi dom fun x => collect ctx fuel (body.instantiate1 x) pool
  | .letE n dom val body _ =>
    pool ← collect ctx fuel val pool
    withLetDecl n dom val fun x => collect ctx fuel (body.instantiate1 x) pool
  | .proj _ _ x | .mdata _ x => collect ctx fuel x pool
  | _ => return pool

private def collectContext (g : MVarId) (pool : Pool := #[]) : MetaM Pool := g.withContext do
  let ctx ← getLCtx
  let mut pool ← collect ctx depthLimit (← g.getType) pool
  for h in ← (← getLocalHyps).filterM isProof do
    pool ← collect ctx depthLimit (← inferType h) pool
  return pool

-- Keep the source order even across substitutions, case splits and simplifications
-- that remove assertions. One let carries the terms through Lean's own context
-- transformations. Its tuple constructors never enter the candidate pool.
private def retainSourceTerms (g : MVarId) (name : Name) : MetaM MVarId := g.withContext do
  let pool ← collectContext g
  let mut packed := mkConst ``Unit.unit
  for (value, _) in pool.reverse do
    packed ← mkAppM ``Prod.mk #[value, packed]
  let goal ← g.define name (← inferType packed) packed
  return (← goal.intro1P).2

private def sourcePool (name : Name) : MetaM Pool := do
  let some decl := (← getLCtx).findFromUserName? name |
    throwError "source terms were lost during preprocessing"
  let some packed := decl.value? | throwError "expected source terms"
  let mut rest := packed
  let mut pool := #[]
  for _ in [:termLimit + 1] do
    if rest.isConstOf ``Unit.unit then return pool
    unless rest.isAppOfArity ``Prod.mk 4 do throwError "malformed source term tuple"
    pool ← insertTerm pool rest.appFn!.appArg!
    rest := rest.appArg!
  throwError "ground term limit exceeded"

-- The frozen pool also supplies a cheap relevance ordering for the final solver.
-- First try instances with a consequent atom whose operands occurred before saturation.
-- If necessary, retry with the complete set of generated implications.
private def focused (pool : Pool) (fuel : Nat) (ty : Expr) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match ty with
    | .forallE _ _ body _ => focused pool fuel body
    | _ =>
      if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Or 2 then
        focused pool fuel ty.appFn!.appArg! || focused pool fuel ty.appArg!
      else
        ty.getAppArgs.all fun x => pool.any (·.1 == x) || !x.hasFVar

private abbrev Instances := Array (Expr × Expr)

-- Extend a typed prefix one binder at a time, reducing each dependent domain
-- after substitution. Proof arguments remain premises of the instance.
private def enumerate (pool : Pool) (fuel : Nat) (prf ty : Expr)
    (guards : Array Expr) (acc : Instances) : MetaM Instances := do
  let fuel + 1 := fuel | throwError "ground binder depth exceeded"
  if let .forallE n dom body bi := ty then
    if ← isProp dom then
      -- A1 places each bounded carrier's well-formedness premise immediately
      -- after its value binder. Abstract the premise again after later arguments
      -- have been supplied. No proof of a guard is manufactured by this pass.
      return ← withLocalDecl n bi dom fun guard =>
        enumerate pool fuel (mkApp prf guard) (body.instantiate1 guard) (guards.push guard) acc
    if bi.isExplicit && !(← isTypeFormerType dom) then
      let mut acc := acc
      for (arg, argType) in pool do
        if ← isDefEq argType dom then
          acc ← enumerate pool fuel (mkApp prf arg) (body.instantiate1 arg) guards acc
      return acc
  if acc.size == tupleLimit then throwError "ground tuple limit exceeded"
  return acc.push (← mkLambdaFVars guards prf, ← mkForallFVars guards ty)

private def instantiate (g : MVarId) (source : Name) : MetaM (MVarId × Array FVarId) := g.withContext do
  let hyps ← (← getLocalHyps).filterM isProof
  let mut universals := #[]
  for h in hyps do
    let ty ← inferType h
    if let .forallE _ dom _ bi := ty then
      if bi.isExplicit && !(← isProp dom) && !(← isTypeFormerType dom) then
        universals := universals.push (h, ty)
  if universals.isEmpty then return (g, #[])
  let pool ← collectContext g (← sourcePool source)
  let mut g := g
  let mut other := #[]
  let mut count := 0
  for (h, ty) in universals do
    for (prf, instType) in ← enumerate pool depthLimit h ty #[] #[] do
      if count == instanceLimit then throwError "ground instance limit exceeded"
      let (f, next) ← g.note ((`ukehiInst).appendIndexAfter count) prf instType
      if !focused pool depthLimit instType then other := other.push f
      g := next
      count := count + 1
  return (g, other)

private def specName (n : Name) : Bool :=
  match n with
  | .str (.str (.str .anonymous "MakotoPkg") modName) fn =>
      modName.startsWith "m_" && fn.startsWith "sf_"
  | _ => false

-- Include transitive, non-recursive callees so nested models unfold in a single simp pass.
private def specClosure (fuel : Nat) (pending seen : List Name) : MetaM (List Name) := do
  match pending with
  | [] => return seen.reverse
  | n :: rest =>
    let fuel + 1 := fuel | throwError "spec function traversal limit exceeded"
    if seen.contains n || (← isRecursiveDefinition n) then
      specClosure fuel rest seen
    else if let .defnInfo info ← getConstInfo n then
      let deps := info.value.getUsedConstants.toList.filter specName
      specClosure fuel (deps ++ rest) (n :: seen)
    else
      specClosure fuel rest seen

private def unfoldSpecs : TacticM Unit := withMainContext do
  let mut names := (← getMainTarget).getUsedConstants.toList.filter specName
  for h in ← getLocalHyps do
    names := names ++ (← inferType h).getUsedConstants.toList.filter specName
  let specs ← specClosure 512 names []
  unless specs.isEmpty do
    let ids := specs.toArray.map mkIdent
    evalTactic (← `(tactic| simp only [$[$ids:ident],*] at *))

private def introBinders : TacticM Unit := liftMetaTactic1 fun g => do
  let n := getIntrosSize (← g.getType)
  return (← g.introNP n).2

-- An existential hypothesis (an exported `assert exists`, an `ensures exists` of a
-- callee) opens a fresh eigenvariable with its guard and body.
private def casesHyp : TacticM Unit := liftMetaTactic fun g => g.withContext do
  for h in ← getLocalHyps do
    let ty ← inferType h
    if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Or 2 || ty.isAppOfArity ``Exists 2 then
      return (← g.cases h.fvarId!).toList.map (·.mvarId)
  throwError "no conjunctive, disjunctive or existential hypothesis"

elab "ukehi_intro" : tactic => introBinders
elab "ukehi_cases_hyp" : tactic => casesHyp
elab "ukehi_specs" : tactic => unfoldSpecs

macro "ukehi_normalize" : tactic => `(tactic|
  (try simp (disch := first | assumption | decide | omega | (unfold Makoto.Seq.len at *; omega))
    [makoto_seq, makoto_word, Makoto.toBool] at *))

macro "ukehi_struct" : tactic => `(tactic|
  (repeat' first
    | ukehi_cases_hyp
    | (apply And.intro <;> first | assumption | ukehi_intro)
    | (apply Iff.intro <;> ukehi_intro)
    | (split at * <;> ukehi_intro)))

-- A closed array's element guard still quantifies over all integers. Rewrite
-- either emitted interval shape to a finite index before kernel evaluation.
elab "ukehi_finite" : tactic => withMainContext do
  if (← getMainTarget).hasFVar then throwError "expected a closed interval"
  evalTactic (← `(tactic|
    (simp only [Makoto.Seq.forall_cells, Makoto.Seq.forall_cells_and]; decide +kernel)))

-- A1's recursive definitions expose one source equation only under their
-- outer domain guard. Specialize the kernel's unfolding theorem at an
-- existing call, prove the guard, then keep the resulting equation as a fact.
-- In particular, the source equation on one side of a goal can refer to the
-- unexpanded recursive call on the other side.
private def addGuardedEquation (call : Expr) : TacticM Unit := withMainContext do
  let .const fn levels := call.getAppFn | return
  let some eqn ← getUnfoldEqnFor? fn | return
  let eqProof := mkAppN (mkConst eqn levels) call.getAppArgs
  let some (_, _, body) := (← inferType eqProof).eq? | return
  let body := body.headBeta
  unless body.isAppOfArity ``dite 5 || body.isAppOfArity ``ite 5 do return
  let args := body.getAppArgs
  let domain := args[1]!
  let witness ← mkFreshExprSyntheticOpaqueMVar domain
  let solved ← tryTactic? <| evalTacticAt (← `(tactic|
    first | assumption | ((repeat' apply And.intro) <;> first | assumption | decide | omega | ukehi_finite)))
    witness.mvarId!
  unless solved == some [] do return
  let lemma := if body.isAppOf ``dite then ``dif_pos else ``if_pos
  let selected := mkAppN (mkConst lemma body.getAppFn.constLevels!)
    #[domain, args[2]!, ← instantiateMVars witness, args[0]!, args[3]!, args[4]!]
  let fact ← mkEqTrans eqProof selected
  let (_, g) ← (← getMainGoal).note (← mkFreshUserName `ukehiEquation) fact
  replaceMainGoal [g]

private def guardedEquations : TacticM Unit := withMainContext do
  let types := #[← getMainTarget] ++ (← (← getLocalHyps).mapM fun h => inferType h)
  let calls ← IO.mkRef #[]
  for ty in types do
    -- Splitting an equivalence can leave its new hypothesis type behind an assigned metavariable.
    (← instantiateMVars ty).forEach fun e => do
      let .const fn _ := e.getAppFn | return
      if e.isApp && !e.hasLooseBVars && !e.hasMVar && specName fn && (← isRecursiveDefinition fn) then
        unless (← calls.get).contains e do calls.modify (·.push e)
  for call in ← calls.get do addGuardedEquation call

elab "ukehi_guarded_equations" : tactic => guardedEquations

-- Rewrite beneath projections, constructors and predicate applications too.
-- Use each specialized equation once in source order. Recursive calls that
-- appear only in the expansion do not start another round of unfolding.
private def rewriteGuardedEquations : TacticM Unit := withMainContext do
  for h in ← getLocalHyps do
    let name ← h.fvarId!.getUserName
    unless name.hasMacroScopes && name.eraseMacroScopes == `ukehiEquation do continue
    if (← getUnsolvedGoals).isEmpty then return
    let id := mkIdent name
    evalTactic (← `(tactic| try simp (config := { singlePass := true }) only [$id:ident] at *))

elab "ukehi_rewrite_equations" : tactic => rewriteGuardedEquations

-- At a join the selected edge exports implications, in source order.
-- Forward their conclusions as each premise becomes available, including
-- nested joins. Only proof premises are consumed here.
private def activateJoinFacts : TacticM Unit := liftMetaTactic1 fun goal => goal.withContext do
  let mut g := goal
  for h in ← (← getLocalHyps).filterM isProof do
    g ← g.withContext do
      let mut ty ← inferType h
      let mut fact := h
      for _ in [:depthLimit] do
        let .forallE _ premise body _ := ty | break
        unless ← isProp premise do break
        let some witness ← findLocalDeclWithType? premise | break
        fact := mkApp fact (mkFVar witness)
        ty := body.instantiate1 (mkFVar witness)
      if fact == h then return g
      let (_, next) ← g.note (← mkFreshUserName `ukehiJoin) fact ty
      return ← next.tryClear h.fvarId!
  return g

elab "ukehi_join" : tactic => activateJoinFacts

elab "ukehi_closed" : tactic => withMainContext do
  if (← getMainTarget).hasFVar then throwError "expected a closed proposition"
  evalTactic (← `(tactic| first | decide +kernel | ukehi_finite))

-- Ground applications satisfying `p` in the given types, in traversal order and
-- without repetition. Subterms under binders of the traversed types are skipped.
private def groundApps (types : Array Expr) (p : Expr → Bool) : MetaM (Array Expr) := do
  let found ← IO.mkRef #[]
  for ty in types do
    (← instantiateMVars ty).forEach fun e => do
      if p e && !e.hasLooseBVars && !e.hasMVar then
        unless (← found.get).contains e do found.modify (·.push e)
  found.get

private def proofHyps : MetaM (Array Expr) := do
  (← getLocalHyps).filterM isProof

private def proofTypes : MetaM (Array Expr) := do
  (← proofHyps).mapM inferType

private def isNumeral (e : Expr) : Bool :=
  e.isAppOfArity ``OfNat.ofNat 3 ||
    (e.isAppOfArity ``Neg.neg 3 && e.appArg!.isAppOfArity ``OfNat.ofNat 3)

-- A product of two integer terms neither of which is a numeral: an atom for `omega`.
private def isProduct (e : Expr) : Bool :=
  e.isAppOfArity ``HMul.hMul 6 && e.getAppArgs[0]!.isConstOf ``Int &&
    !isNumeral e.appFn!.appArg! && !isNumeral e.appArg!

private def noteFact (g : MVarId) (name : Name) (prf : Expr) : MetaM MVarId := g.withContext do
  return (← g.note name prf).2

private def omegaProves (prop : Expr) : TacticM (Option Expr) := do
  let side ← mkFreshExprSyntheticOpaqueMVar prop
  let solved ← tryTactic? <| evalTacticAt (← `(tactic| omega)) side.mvarId!
  if solved == some [] then return some (← instantiateMVars side) else return none

-- `Makoto.Seq.len` is an atom for linear arithmetic, which does not know that a
-- length is nonnegative. Record that fact for each ground length in the goal
-- (at most `termLimit` of them, in traversal order), then run `omega`.
-- If that fails, record the sign of each nonlinear product `a * b` (at most
-- `termLimit` of them) whose factors `omega` shows positive or nonnegative, and retry.
elab "ukehi_omega" : tactic => withMainContext do
  let types := #[← getMainTarget] ++ (← proofTypes)
  let lens ← groundApps types (·.isAppOfArity ``Makoto.Seq.len 2)
  let mut g ← getMainGoal
  for len in lens.toList.take termLimit do
    g ← noteFact g `ukehiLength (← mkAppM ``Makoto.Seq.len_nonneg #[len.appArg!])
  replaceMainGoal [g]
  let products ← groundApps types isProduct
  if products.isEmpty then
    evalTactic (← `(tactic| omega))
    return
  if ← tryTactic (evalTactic (← `(tactic| omega))) then return
  withMainContext do
    let mut g ← getMainGoal
    let zero := mkIntLit 0
    for p in products.toList.take termLimit do
      let a := p.appFn!.appArg!
      let b := p.appArg!
      if let (some ha, some hb) := (← omegaProves (← mkAppM ``LT.lt #[zero, a]),
          ← omegaProves (← mkAppM ``LT.lt #[zero, b])) then
        g ← noteFact g `ukehiSign (← mkAppM ``Int.mul_pos #[ha, hb])
      else if let (some ha, some hb) := (← omegaProves (← mkAppM ``LE.le #[zero, a]),
          ← omegaProves (← mkAppM ``LE.le #[zero, b])) then
        g ← noteFact g `ukehiSign (← mkAppM ``Int.mul_nonneg #[ha, hb])
    replaceMainGoal [g]
  evalTactic (← `(tactic| omega))

macro "ukehi_leaf" : tactic => `(tactic|
  first | assumption | rfl | contradiction | decide | ukehi_closed | ukehi_omega)

-- Backward chaining through one universal hypothesis. A conjunct of its conclusion
-- is unified with the target at reducible transparency. Every value binder must be
-- determined by that unification. The remaining proof premises go to the leaf solver.
private def conjuncts (fuel : Nat) (prf ty : Expr) (acc : Array (Expr × Expr)) :
    MetaM (Array (Expr × Expr)) := do
  let fuel + 1 := fuel | return acc
  let acc := acc.push (prf, ty)
  unless ty.isAppOfArity ``And 2 do return acc
  let a := ty.appFn!.appArg!
  let b := ty.appArg!
  let acc ← conjuncts fuel (mkApp3 (mkConst ``And.left) a b prf) a acc
  conjuncts fuel (mkApp3 (mkConst ``And.right) a b prf) b acc

private def chainWith (g : MVarId) (h : Expr) : MetaM (Option (List MVarId)) := g.withContext do
  let ty ← inferType h
  let .forallE _ dom _ bi := ty | return none
  unless bi.isExplicit && !(← isProp dom) && !(← isTypeFormerType dom) do return none
  let target ← instantiateMVars (← g.getType)
  let (xs, _, body) ← forallMetaTelescope ty
  for (prf, conclusion) in ← conjuncts depthLimit (mkAppN h xs) body #[] do
    let saved ← saveState
    if ← withReducible (isDefEq conclusion target) then
      let mut premises := #[]
      let mut determined := true
      for x in xs do
        let value ← instantiateMVars x
        if value.isMVar then
          if ← isProp (← inferType value) then premises := premises.push value.mvarId!
          else determined := false
      if determined then
        g.assign (← instantiateMVars prf)
        return some premises.toList
    saved.restore
  return none

elab "ukehi_chain" : tactic => withMainContext do
  let g ← getMainGoal
  for h in ← proofHyps do
    let saved ← saveState
    let some premises ← chainWith g h | continue
    setGoals premises
    if ← tryTactic (evalTactic (← `(tactic| all_goals ((repeat' apply And.intro) <;> ukehi_leaf)))) then
      if (← getUnsolvedGoals).isEmpty then return
    saved.restore
  throwError "no universal hypothesis concludes the target"

private def enumCellLimit := 64
private def enumCaseLimit := 1024

-- The number of cells of a list literal `[a, b, …]`.
private def literalLength? (fuel : Nat) (e : Expr) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if e.isAppOfArity ``List.nil 1 then some 0
    else if e.isAppOfArity ``List.cons 3 then (literalLength? fuel e.appArg!).map (· + 1)
    else none

-- An existential claim `∃ x, P x` (A1 prints a ranged one as `∃ x : Int, (lo ≤ x ∧ x < hi) ∧ P`).
-- Candidate witnesses, in order: the cells `0 … n - 1` of each closed list literal
-- that `P` indexes by `x` (at most `enumCellLimit` cells), then the ground terms of
-- the goal and hypotheses of the binder's type, in collection order. At most
-- `termLimit` candidates are tried; each instance goes to the leaf solver.
private def witnessCandidates (g : MVarId) (α body : Expr) : MetaM (Array Expr) := g.withContext do
  let mut out := #[]
  if α.isConstOf ``Int then
    out ← withLocalDeclD `x α fun x => do
      let gets ← groundApps #[body.beta #[x]] fun e =>
        e.isAppOfArity ``Makoto.Seq.get 4 && e.appArg! == x && !e.appFn!.appArg!.hasFVar
      let mut cells := #[]
      for e in gets do
        if let some n := literalLength? (enumCellLimit + 1) e.appFn!.appArg! then
          if n ≤ enumCellLimit then
            for k in [0:n] do
              unless cells.contains (mkIntLit k) do cells := cells.push (mkIntLit k)
      return cells
  -- A context beyond the pool limit contributes no ground candidates.
  let pool ← try collectContext g catch _ => pure #[]
  for (t, ty) in pool do
    if out.size ≥ termLimit then break
    if !out.contains t && (← withReducible (isDefEq ty α)) then out := out.push t
  return out.extract 0 termLimit

elab "ukehi_witness" : tactic => withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  unless target.isAppOfArity ``Exists 2 do throwError "not an existential claim"
  let α := target.appFn!.appArg!
  let body := target.appArg!
  for c in ← witnessCandidates g α body do
    let saved ← saveState
    let inst ← mkFreshExprSyntheticOpaqueMVar (body.beta #[c]).headBeta
    g.assign (mkApp4 (mkConst ``Exists.intro target.getAppFn.constLevels!) α body c inst)
    setGoals [inst.mvarId!]
    if ← tryTactic (evalTactic (← `(tactic| first | ukehi_closed |
        ((repeat' apply And.intro) <;> first | ukehi_leaf | ((try subst_vars); ukehi_chain))))) then
      if (← getUnsolvedGoals).isEmpty then return
    saved.restore
  throwError "no candidate witness discharges the existential claim"

-- Eliminate an already instantiated implication using the current context.
-- Only proof binders may be consumed here. Value witnesses come from the frozen pool.
private def applyGuarded : TacticM Unit := withMainContext do
  let g ← getMainGoal
  for h in ← getLocalHyps do
    let ty ← inferType h
    if !ty.isForall then continue
    let eligible ← forallTelescope ty fun xs _ => xs.allM (fun x => liftMetaM (isProof x))
    unless eligible do continue
    let success ← tryTactic do
      replaceMainGoal (← g.apply h)
      evalTactic (← `(tactic| all_goals (repeat' apply And.intro) <;> ukehi_leaf))
    if success then return
  throwError "no discharged implication"

elab "ukehi_guard" : tactic => applyGuarded

macro "ukehi_finish" : tactic => `(tactic|
  first
  | ukehi_leaf
  | ukehi_guard
  | ((try subst_vars); ukehi_chain)
  | ukehi_witness
  | (apply Or.inl <;> first | ukehi_leaf | ukehi_guard)
  | (apply Or.inr <;> first | ukehi_leaf | ukehi_guard))

private def afterInstances : TacticM Unit := do
  evalTactic (← `(tactic| first | ukehi_finish |
    (ukehi_normalize; all_goals (ukehi_struct <;> ukehi_intro <;> ukehi_finish))))

private def saturate (source : Name) : TacticM Unit := do
  let (g, others) ← instantiate (← getMainGoal) source
  replaceMainGoal [g]
  let saved ← saveState
  if !others.isEmpty then
    replaceMainGoal [← g.tryClearMany others]
    if ← tryTactic afterInstances then return
    saved.restore
  unless ← tryTactic afterInstances do
    throwError "ground instances did not discharge this goal"

-- Integer variables that index a closed list literal, with the literal and its number
-- of cells, in order of first occurrence in the target and then the hypotheses.
private def literalIndices (g : MVarId) : MetaM (Array (FVarId × Expr × Nat)) := g.withContext do
  let gets ← groundApps (#[← g.getType] ++ (← proofTypes)) fun e =>
    e.isAppOfArity ``Makoto.Seq.get 4 && e.appArg!.isFVar && !e.appFn!.appArg!.hasFVar
  let mut out := #[]
  for e in gets do
    let some n := literalLength? (enumCellLimit + 1) e.appFn!.appArg! | continue
    let x := e.appArg!.fvarId!
    if n ≤ enumCellLimit && !out.any (·.1 == x) then out := out.push (x, e.appFn!.appArg!, n)
  return out

-- Prove `x < 0 ∨ x = 0 ∨ … ∨ x = n - 1 ∨ len L ≤ x` by linear arithmetic with the length
-- of `L` evaluated, and split the goal: one case per cell, with `x` substituted, and the
-- two cases outside the cells, where the lookup is the carrier default.
private def splitIndex (g : MVarId) (x : FVarId) (literal : Expr) (n : Nat) :
    TacticM (Option (List MVarId)) := g.withContext do
  let xe := mkFVar x
  let above ← mkAppM ``LE.le #[← mkAppM ``Makoto.Seq.len #[literal], xe]
  let below ← mkAppM ``LT.lt #[xe, mkIntLit 0]
  let mut cells := above
  for k in (List.range n).reverse do
    cells := mkOr (← mkEq xe (mkIntLit k)) cells
  cells := mkOr below cells
  let side ← mkFreshExprSyntheticOpaqueMVar cells
  let solved ← tryTactic? <| evalTacticAt (← `(tactic|
    ((try simp only [Makoto.Seq.len, List.length_cons, List.length_nil] at *); omega)))
    side.mvarId!
  unless solved == some [] do return none
  let (h, g) ← (← g.assert `ukehiCell cells (← instantiateMVars side)).intro1P
  let #[low, rest] ← g.cases h | throwError "unexpected index cases"
  let #[hLow] := low.fields | throwError "unexpected index case"
  let mut out := #[(low.mvarId, some (hLow.fvarId!, ``Makoto.Seq.get_of_neg))]
  let #[hRest] := rest.fields | throwError "unexpected index case"
  let mut rest := (rest.mvarId, hRest.fvarId!)
  for _ in [0:n] do
    let #[hit, miss] ← rest.1.cases rest.2 | throwError "unexpected index cases"
    let #[eq] := hit.fields | throwError "unexpected index case"
    let #[next] := miss.fields | throwError "unexpected index case"
    out := out.push (← subst hit.mvarId eq.fvarId!, none)
    rest := (miss.mvarId, next.fvarId!)
  out := out.push (rest.1, some (rest.2, ``Makoto.Seq.get_of_len_le))
  let mut goals := #[]
  for (b, outside) in out do
    let some (hb, lemma) := outside | goals := goals.push b; continue
    let eq ← b.withContext do mkAppM lemma #[literal, mkFVar hb]
    let (e, b) ← (← b.withContext do b.assert `ukehiOutside (← inferType eq) eq).intro1P
    setGoals [b]
    let id := mkIdent (← b.withContext do e.getUserName)
    evalTactic (← `(tactic| (try simp only [$id:ident, Int.default_eq_zero] at *); try clear $id:ident))
    goals := goals ++ (← getGoals).toArray
  return some goals.toList

private def enumerateIndices (fuel : Nat) (g : MVarId) (cases : IO.Ref Nat) :
    TacticM (List MVarId) := do
  let fuel + 1 := fuel | return [g]
  for (x, literal, n) in ← literalIndices g do
    if (← cases.get) + n + 2 > enumCaseLimit then continue
    let some branches ← splitIndex g x literal n | continue
    cases.modify (· + n + 2)
    let mut out := []
    for b in branches do out := out ++ (← enumerateIndices fuel b cases)
    return out
  return [g]

-- A quantifier over the cells of a closed list literal is decided cell by cell.
-- Enumerate each index variable over the literal's cells and the two ranges outside
-- them, at most `enumCellLimit` cells and `enumCaseLimit` cases per goal, then
-- evaluate the closed instances.
elab "ukehi_enumerate" : tactic => do
  let g ← getMainGoal
  let leaves ← enumerateIndices depthLimit g (← IO.mkRef 0)
  if leaves == [g] then return
  let mut remaining := #[]
  for leaf in leaves do
    setGoals [leaf]
    unless ← tryTactic (evalTactic (← `(tactic|
        first | ukehi_closed | ukehi_omega | (ukehi_normalize; done)))) do
      remaining := remaining.push leaf
  setGoals remaining.toList

-- A universal hypothesis over the cells of a closed list literal, such as a search
-- summary `∀ i, (0 ≤ i ∧ i < len L) → get L i ≠ v`: its first binder indexes the
-- literal. Add its instances at the cells `0 … n - 1` (at most `enumCellLimit` cells and
-- `enumCaseLimit` instances per goal). Their guards stay premises for normalization.
elab "ukehi_cells" : tactic => withMainContext do
  let mut g ← getMainGoal
  let mut count := 0
  for h in ← proofHyps do
    let ty ← instantiateMVars (← inferType h)
    let .forallE name dom body bi := ty | continue
    unless bi.isExplicit && dom.isConstOf ``Int do continue
    let cells ← withLocalDeclD name dom fun x => do
      let gets ← groundApps #[body.instantiate1 x] fun e =>
        e.isAppOfArity ``Makoto.Seq.get 4 && e.appArg! == x && !e.appFn!.appArg!.hasFVar
      let mut cells := 0
      for e in gets do
        if let some n := literalLength? (enumCellLimit + 1) e.appFn!.appArg! then
          if n ≤ enumCellLimit then cells := max cells n
      return cells
    if cells == 0 || count + cells > enumCaseLimit then continue
    for k in [0:cells] do
      g ← noteFact g `ukehiCell (mkApp h (mkIntLit k))
    count := count + cells
  replaceMainGoal [g]

private def prepare : TacticM Unit := do
  evalTactic (← `(tactic| all_goals ukehi_specs))
  evalTactic (← `(tactic| all_goals (ukehi_intro; subst_vars)))
  evalTactic (← `(tactic| all_goals try simp only
    [decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_false'] at *))
  -- Resolve the executable path before opening any universal in the claim.
  -- A whole quantified invariant can then carry across the selected edge.
  evalTactic (← `(tactic| all_goals repeat' ukehi_cases_hyp))
  evalTactic (← `(tactic| all_goals (ukehi_join; subst_vars)))
  evalTactic (← `(tactic| all_goals ukehi_enumerate))
  evalTactic (← `(tactic| all_goals ukehi_struct))
  -- Case splits on matches open payload variables, which may index literals too.
  evalTactic (← `(tactic| all_goals (ukehi_cells; ukehi_enumerate)))
  evalTactic (← `(tactic| all_goals ukehi_guarded_equations))
  evalTactic (← `(tactic| all_goals ukehi_normalize))
  evalTactic (← `(tactic| all_goals (ukehi_intro; ukehi_struct)))

-- Limit each trial within the portfolio budget and restore the entire
-- tactic state on failure.
private def shortTrial (tactic : TacticM Unit) : TacticM Bool := do
  let budget := min (20000 * 1000) ((← getRemainingHeartbeats) / 4)
  if budget == 0 then return false
  let before ← saveState
  let solved ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := budget }) do
      withCurrHeartbeats do
        tactic
        return (← getUnsolvedGoals).isEmpty)
    (fun _ => pure false)
  unless solved do before.restore
  return solved

-- Solve straight-line paths before unfolding models or splitting branches.
-- Makoto generates first-order values. Leave higher-order proof-library
-- lemmas to the explicit instantiation strategy.
private def direct : TacticM Bool := withMainContext do
  let mut repeats := #[]
  for localDecl in ← getLCtx do
    if localDecl.type.isForall && !(← isProp localDecl.type) then return false
    if let some (_, lhs, rhs) := localDecl.type.eq? then
      if rhs.isAppOfArity ``List.replicate 3 then repeats := repeats.push lhs
  -- A repeated value has one symbolic read rule at every in-bounds index.
  -- The generated program binds the repeated array to a local before the read.
  let repeatRead := (← getMainTarget).find? fun e =>
    e.isAppOfArity ``Makoto.Seq.get 4 &&
      (e.appFn!.appArg!.isAppOfArity ``List.replicate 3 || repeats.contains e.appFn!.appArg!)
  if repeatRead.isSome then
    if ← shortTrial (evalTactic (← `(tactic|
        (subst_vars; simp (disch := omega) only
          [Makoto.Seq.len_replicate, Makoto.Seq.get_replicate] at * <;> omega)))) then return true
  shortTrial (evalTactic (← `(tactic| first | assumption | rfl | omega | grind)))

-- The same interval syntax describes short arrays and entire machine words.
-- Only enumerate a source interval automatically when its size is known to fit.
private def smallInterval (target : Expr) : MetaM Bool := do
  let .forallE _ (.const ``Int _) (.forallE _ guard body _) _ := target | return false
  let (lower, upper) ←
    if guard.isAppOfArity ``And 2 then pure (guard.appFn!.appArg!, guard.appArg!)
    else if let .forallE _ upper _ _ := body then pure (guard, upper)
    else return false
  unless lower.isAppOfArity ``LE.le 4 && upper.isAppOfArity ``LT.lt 4 do return false
  let some lo ← getIntValue? lower.appFn!.appArg! | return false
  let limit := upper.appArg!
  let hi? ← if limit.isAppOfArity ``Makoto.Seq.len 2 then
    pure ((literalLength? (enumCellLimit + 1) limit.appArg!).map Int.ofNat)
  else getIntValue? limit
  return hi?.any fun hi => (hi - lo).toNat ≤ enumCellLimit

private def portfolio : TacticM Unit := do
  if ← smallInterval (← getMainTarget) then
    if ← shortTrial (evalTactic (← `(tactic| ukehi_finite))) then return
  introBinders
  if ← direct then return
  let before ← saveState
  prepare
  if ← tryTactic (evalTactic (← `(tactic| all_goals ukehi_finish))) then return
  before.restore
  let g ← getMainGoal
  let name ← mkFreshUserName `ukehiSource
  try replaceMainGoal [← retainSourceTerms g name]
  catch e => throwError "ukehi_auto left an open goal\n{g}\n{e.toMessageData}"
  prepare
  evalTactic (← `(tactic| all_goals ukehi_rewrite_equations))
  let mut failures := #[]
  for g in ← getUnsolvedGoals do
    setGoals [g]
    if ← tryTactic (evalTactic (← `(tactic| ukehi_finish))) then continue
    try saturate name
    catch err =>
      failures := failures.push m!"{g}\n{err.toMessageData}"
  unless failures.isEmpty do
    throwError "ukehi_auto left open goals\n{MessageData.joinSep failures.toList m!"\n"}"

-- Keep enough of the enclosing declaration's budget for its next tactic
-- when search fails (for example, a counterexample after fail_if_success).
-- Core tracks a thousand internal heartbeats per user-facing heartbeat.
private def boundedPortfolio : TacticM Unit := do
  let limit := 100000 * 1000
  let remaining ← getRemainingHeartbeats
  let budget := if (← getMaxHeartbeats) == 0 then limit
    else min limit (remaining * 3 / 4)
  let g ← getMainGoal
  if budget == 0 then throwError "ukehi_auto exhausted its search budget\n{g}"
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := budget }) do
      withCurrHeartbeats (withoutRecover portfolio))
    (fun ex => do
      if ex.isMaxHeartbeat then throwError "ukehi_auto exhausted its search budget\n{g}"
      throw ex)

elab "ukehi_auto" : tactic => focus boundedPortfolio

macro "ukehi_arith" : tactic => `(tactic| first | omega | ukehi_auto)
macro "ukehi_bits" : tactic => `(tactic| first | (ukehi_normalize <;> ukehi_leaf) | ukehi_auto)
macro "ukehi_compute" : tactic => `(tactic| first | decide +kernel | ukehi_auto)

elab "ukehi_unfold" "[" ids:ident,* "]" : tactic => focus do
  for id in ids.getElems do
    let _ ← realizeGlobalConstNoOverloadWithInfo id
    evalTactic (← `(tactic| try unfold $id:ident at *))
  boundedPortfolio

end Makoto.Proof.Portfolio

namespace Makoto.Proof.ClosedFold
open Lean Meta Elab Tactic

-- An exported recursive definition uses a classical guard. To evaluate a closed
-- call, prove the guard at each visited index and transport the recurrence to
-- Nat.rec. Its result can then be reduced by the kernel.
theorem bySteps {α : Type} (f : Int → α) (start : Int) (n : Nat) (base : α)
    (step : Int → α → α) (domain : Int → Prop)
    (hd : ∀ i : Fin n, domain (start + (i.val + 1 : Nat)))
    (initial : f start = base)
    (next : ∀ i, start < i → domain i → f i = step i (f (i - 1))) :
    f (start + n) =
      Nat.rec (motive := fun _ => α) base (fun j a => step (start + (j + 1 : Nat)) a) n := by
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    have h : domain (start + ((n + 1 : Nat) : Int)) := hd ⟨n, by omega⟩
    rw [next _ (by omega) h, show start + ((n + 1 : Nat) : Int) - 1 = start + n by omega, ih]
    exact fun i => hd ⟨i.val, by omega⟩

private structure Recurrence where
  low : Expr
  base : Expr
  step : Expr
  domain : Expr
  equation : Name

-- Read a candidate step from the equation. Even when a definition has this
-- shape, the tactic must still prove that every recursive occurrence uses the
-- predecessor and that the base, guards and selected endpoint all agree.
private def recurrence (call : Expr) : MetaM Recurrence := do
  let .const fn levels := call.getAppFn | throwError "expected a definition"
  let some eqn ← getUnfoldEqnFor? fn | throwError "no unfolding equation for {fn}"
  withLocalDeclD `i (mkConst ``Int) fun i => do
    let proof := mkAppN (mkConst eqn levels) (mkApp call.appFn! i).getAppArgs
    let some (_, _, body) := (← inferType proof).eq? | throwError "expected an equation"
    let body := body.headBeta
    unless body.isAppOfArity ``dite 5 do throwError "expected a domain guard"
    let args := body.getAppArgs
    let .lam _ _ branch _ := args[3]! | throwError "expected a guarded branch"
    unless branch.isAppOfArity ``dite 5 do throwError "expected a base case"
    let a := branch.getAppArgs
    let some (_, lhs, low) := a[1]!.eq? | throwError "expected an equality at the base case"
    unless lhs == i do throwError "expected the final argument to index the recurrence"
    let .lam _ _ base _ := a[3]! | throwError "expected an initial value"
    let .lam _ _ rhs _ := a[4]! | throwError "expected a step"
    if low.hasFVar || base.hasFVar || low.hasLooseBVars || base.hasLooseBVars || rhs.hasLooseBVars then
      throwError "expected a fixed lower bound, fixed initial value and independent branches"
    let step ← withLocalDeclD `prev args[0]! fun prev => do
      let body := rhs.replace fun e =>
        if e.isApp && e.appFn! == call.appFn! then some prev else none
      mkLambdaFVars #[i, prev] body
    return { low, base, step, domain := ← mkLambdaFVars #[i] args[1]!, equation := eqn }

private def discharge (goal : Expr) (tactic : Syntax) : TacticM Unit := do
  let goals ← evalTacticAt tactic goal.mvarId!
  unless goals.isEmpty do throwError "could not establish the recurrence"

-- With an explicit starting index the fold retains the call at that index.
-- This lets a proof handle a boundary step separately before continuing.
private def foldCall (fn : Syntax) (startAt : Option Nat) : TacticM Unit := withMainContext do
  let name ← realizeGlobalConstNoOverloadWithInfo fn
  let target ← instantiateMVars (← getMainTarget)
  let arity := (← getConstInfo name).type.getForallArity
  if arity == 0 then throwError "expected an indexed call"
  let some call := target.find? fun e =>
      e.isAppOfArity name arity && !e.hasLooseBVars && !e.hasFVar && !e.hasMVar
    | throwError "no closed call of {name}"
  let r ← recurrence call
  let start := startAt.map (fun k => mkIntLit k) |>.getD r.low
  let base := if startAt.isSome then mkApp call.appFn! start else r.base
  let n ← mkAppM ``Int.toNat #[← mkAppM ``HSub.hSub #[call.appArg!, start]]
  let proof ← mkAppM ``bySteps #[call.appFn!, start, n, base, r.step, r.domain]
  let ty ← inferType proof
  let hd ← mkFreshExprSyntheticOpaqueMVar ty.bindingDomain!
  let ty := ty.bindingBody!.instantiate1 hd
  let initial ← mkFreshExprSyntheticOpaqueMVar ty.bindingDomain!
  let next ← mkFreshExprSyntheticOpaqueMVar (ty.bindingBody!.instantiate1 initial).bindingDomain!
  let eqName := mkIdent r.equation
  let guard ← `(tactic| first | decide +kernel | ukehi_finite)
  discharge hd guard
  if startAt.isSome then
    discharge initial (← `(tactic| rfl))
  else
    discharge initial (← `(tactic| rw [$eqName:ident, dif_pos (by $guard:tactic), dif_pos rfl]))
  discharge next (← `(tactic| intro i hi h; rw [$eqName:ident, dif_pos h, dif_neg (by omega)] <;> rfl))
  let proof ← instantiateMVars (mkApp3 proof hd initial next)
  let proof ← mkAppM ``Eq.trans #[← mkEqRefl call, proof]
  let g ← getMainGoal
  let result ← g.rewrite target proof
  let g ← g.replaceTargetEq result.eNew result.eqProof
  replaceMainGoal (g :: result.mvarIds)

elab "ukehi_fold " fn:ident : tactic => foldCall fn none
elab "ukehi_fold " fn:ident " from " k:num : tactic => foldCall fn (some k.getNat)

end Makoto.Proof.ClosedFold
