import Std.Data.String.ToInt
import audit.NativeProof.StatementOperands
import audit.NativeProof.StatementTermSyntax
import audit.NativeProof.StatementBindings

set_option linter.unusedSimpArgs false

namespace NativeProof.StatementTerms
open StatementPrinter StatementCarrierSource StatementOperandRules
open StatementTermSource (Printer PM Bv Pat push scopePush close lookup search openB
  printAtomic isAtomic isNameLike carrierAtomic)
open StatementTermSource renaming term → rterm, carrier → rcarrier, choose → rchoose

abbrev RT := StatementTermSource.Term
abbrev enc : RT → Lean.Json := StatementTermSyntax.term

/-! ## State correspondence -/

/-- The state of the Makoto printer for an output buffer and an independent printer state. The
Makoto printer keeps the innermost binder last; the independent printer keeps it first. -/
def toP (out : String) (s : State) : Printer :=
  { out, scope := s.scope.reverse, nextZ := s.nextZ, nextWitness := s.witness, nextLet := s.matchLet }

/-- `r` appends exactly the text `w o` of each independent result `o` and reaches the
corresponding state, and fails exactly when the independent computation fails. The scope
recorded after the call is the scope before it. -/
def Sim {α} (r : PM Unit) (m : M α) (w : α → String) : Prop :=
  ∀ out s, (r.run (toP out s)).toOption =
    ((m.run s).toOption.map fun (o, s') => ((), toP (out ++ w o) {s' with scope := s.scope}))

/-- A successful independent computation returns with its initial scope. -/
def Keep {α} (m : M α) : Prop :=
  ∀ s, ((m.run s).toOption).map (fun (o, s') => (o, {s' with scope := s.scope})) = (m.run s).toOption

def normS {α} (m : M α) : M α := fun s =>
  (m s).map fun (o, s') => (o, {s' with scope := s.scope})

theorem normS_eq {α} {m : M α} (k : Keep m) : normS m = m := by
  funext s
  have h := k s
  simp only [normS]
  cases e : m s with
  | error err => rfl
  | ok r =>
    obtain ⟨o, s'⟩ := r
    simp only [StateT.run, e, Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    simp only [Except.map, h.2]

theorem normS_run {α} (m : M α) (s : State) :
    ((normS m).run s).toOption = ((m.run s).toOption).map (fun (o, s') => (o, {s' with scope := s.scope})) := by
  simp only [normS, StateT.run]
  cases m s <;> rfl

/-! ## Primitive operations of the Makoto printer on corresponding states -/

theorem push_run (x out : String) (s : State) : (push x).run (toP out s) = .ok ((), toP (out ++ x) s) := rfl

theorem rcarrier_run (c : Ty) (out : String) (s : State) :
    (rcarrier c).run (toP out s) = .ok ((), toP (out ++ render c) s) := rfl

theorem carrierAtomic_run (c : Ty) (out : String) (s : State) :
    (carrierAtomic c).run (toP out s) = .ok ((), toP (out ++ wrap c (render c)) s) := rfl

theorem scopePush_run (id : Nat) (n out : String) (s : State) :
    (scopePush id n).run (toP out s) = .ok ((), toP out {s with scope := (id, n) :: s.scope}) := by
  simp [scopePush, toP, StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    List.reverse_cons]
  rfl

theorem close_one_run (e : Nat × String) (sc : List (Nat × String)) (out : String) (s : State) :
    (close 1).run (toP out {s with scope := e :: sc}) = .ok ((), toP out {s with scope := sc}) := by
  simp [close, toP, StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    List.reverse_cons, List.take_append]
  rfl

theorem close_zero_run (p : Printer) : (close 0).run p = .ok ((), p) := by
  simp [close, StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  rfl

/-! A printer may keep the error of a nested call, close the binder and only then return the
error. `ob_term` has no such step: it sets a flag and goes on. The two lemmas compare the
two ways. They relate this model to the reference that kept the error. -/

/-- `let r = call;` keeps the result. The state after a failed call is never observed,
because every such `r` is returned by `r?` after closing its binders. -/
def capture (x : PM Unit) : PM (Except String Unit) := fun p =>
  match x p with
  | .ok (u, q) => .ok (.ok u, q)
  | .error e => .ok (.error e, p)

/-- `r?` returns a kept error. -/
def propagate (r : Except String Unit) : PM Unit := liftM r

/-- `let r = call; close(n); r?;` followed by `k` behaves as the call, the close and `k`. -/
theorem capture_then (x : PM Unit) (n : Nat) (k : PM Unit) :
    (do let r ← capture x; close n; propagate r; k) = (do x; close n; k) := by
  funext p
  show (capture x p >>= _) = (x p >>= _)
  simp only [capture]
  cases x p with
  | error e => rfl
  | ok r => rfl

theorem capture_last (x : PM Unit) (n : Nat) :
    (do let r ← capture x; close n; propagate r) = (do x; close n) := by
  funext p
  show (capture x p >>= _) = (x p >>= _)
  simp only [capture]
  cases x p with
  | error e => rfl
  | ok r => rfl

theorem toOption_bind {ε α β} (x : Except ε α) (f : α → Except ε β) :
    (x >>= f).toOption = x.toOption.bind (fun a => (f a).toOption) := by
  cases x <;> rfl

theorem toOption_ok {ε α} (a : α) : (Except.ok a : Except ε α).toOption = some a := rfl
theorem toOption_pure {ε α} (a : α) : (pure a : Except ε α).toOption = some a := rfl

theorem bind_some_map {α β} (x : Option α) (f : α → β) : x.bind (fun a => some (f a)) = x.map f := by
  cases x <;> rfl


/-! ## Fuel needed by the independent printer -/

mutual
/-- Every child term is visited with one less unit of fuel and every carrier with the same
fuel, as in `StatementPrinter.term`. -/
def depth (t : RT) : Nat := match t with
  | .Type c => StatementCarriers.height c
  | .App h args => max (depth h) (depthList args) + 1
  | .Infix _ a b => max (depth a) (depth b) + 1
  | .Not a | .Neg a | .BNot a => depth a + 1
  | .Forall _ c body | .Exists _ c body => max (StatementCarriers.height c) (depth body + 1)
  | .Let _ c v body => max (StatementCarriers.height c) (max (depth v) (depth body) + 1)
  | .Ite c a b | .Dite _ c a b => max (depth c) (max (depth a) (depth b)) + 1
  | .CIte k c a b | .CDite k _ c a b =>
    max (StatementCarriers.height k) (max (depth c) (max (depth a) (depth b)) + 1)
  | .Match s arms => max (depth s) (depthArms arms) + 1
  | .Proj e _ => depth e + 1
  | .StructLit c fields => max (StatementCarriers.height c) (depthFields fields + 1)
  | .StructUpdate e _ v => max (depth e) (depth v) + 1
  | .ListLit c xs => max (StatementCarriers.height c) (depthList xs + 1)
  | .NoneLit c => StatementCarriers.height c
  | _ => 1
termination_by structural t
def depthList (xs : List RT) : Nat := match xs with
  | [] => 0
  | x :: rest => max (depth x) (depthList rest)
termination_by structural xs
def depthArms (xs : List (Pat × RT)) : Nat := match xs with
  | [] => 0
  | (_, b) :: rest => max (depth b) (depthArms rest)
termination_by structural xs
def depthFields (xs : List (String × RT)) : Nat := match xs with
  | [] => 0
  | (_, v) :: rest => max (depth v) (depthFields rest)
termination_by structural xs
end

theorem height_pos (c : Ty) : 1 ≤ StatementCarriers.height c := by
  cases c <;> simp [StatementCarriers.height]

theorem depth_pos (t : RT) : 1 ≤ depth t := by
  cases t <;> simp [depth, height_pos] <;> omega

/-- The observer's carrier encoding is the one used by the carrier correspondence proof. -/
theorem carrier_raw (c : Ty) : StatementTermSyntax.carrier c = StatementCarriers.raw c := by
  induction c with
  | map k v hk hv => simp [StatementTermSyntax.carrier, StatementCarriers.raw, hk, hv]
  | list e ih | vector e ih | set e ih | option e ih => simp [StatementTermSyntax.carrier, StatementCarriers.raw, ih]
  | _ => rfl

/-! ## Operand flags, from the operand classification proof -/

/-- The operand-classification view of a term: only types, application heads and
projection bases are examined recursively. -/
def view : RT → StatementOperands.View
  | .Var id => .fixed (.fVar id)
  | .Const c => .fixed (.fConst c)
  | .Hole => .fixed .fHole
  | .Ctor m t v => .fixed (.fCtor m t v)
  | .SpecFn m n => .fixed (.fSpecFn m n)
  | .Int n => .fixed (.fInt (toString n))
  | .Nat n => .fixed (.fNat (toString n))
  | .True => .fixed .fTrue
  | .False => .fixed .fFalse
  | .BTrue => .fixed .fBTrue
  | .BFalse => .fixed .fBFalse
  | .Unit => .fixed .fUnit
  | .Type c => .ty c
  | .App h args => .app (view h) (StatementTermSyntax.terms args)
  | .Infix op a b => .fixed (.fInfix (operatorTag op) (enc a) (enc b))
  | .Not a => .fixed (.fNot (enc a))
  | .Neg a => .fixed (.fNeg (enc a))
  | .BNot a => .fixed (.fBNot (enc a))
  | .Forall b c body => .fixed (.fForall (StatementTermSyntax.binder b) (StatementTermSyntax.carrier c) (enc body))
  | .Exists b c body => .fixed (.fExists (StatementTermSyntax.binder b) (StatementTermSyntax.carrier c) (enc body))
  | .Let b c v body => .fixed (.fLet (StatementTermSyntax.binder b) (StatementTermSyntax.carrier c) (enc v) (enc body))
  | .Ite c a b => .fixed (.fIte (enc c) (enc a) (enc b))
  | .Dite w c a b => .fixed (.fDite (StatementTermSyntax.binder w) (enc c) (enc a) (enc b))
  | .CIte k c a b => .fixed (.fCIte (StatementTermSyntax.carrier k) (enc c) (enc a) (enc b))
  | .CDite k w c a b =>
    .fixed (.fCDite (StatementTermSyntax.carrier k) (StatementTermSyntax.binder w) (enc c) (enc a) (enc b))
  | .Match s arms => .fixed (.fMatch (enc s) (.arr ⟨StatementTermSyntax.encodeArms arms⟩))
  | .Proj e f => .proj (view e) f
  | .StructLit c fields =>
    .fixed (.fStructLit (StatementTermSyntax.carrier c) (.arr ⟨StatementTermSyntax.encodeFields fields⟩))
  | .StructUpdate e f v => .fixed (.fStructUpdate (enc e) f (enc v))
  | .ListLit c xs => .fixed (.fListLit (StatementTermSyntax.carrier c) (.arr ⟨StatementTermSyntax.terms xs⟩))
  | .NoneLit c => .fixed (.fNoneLit (StatementTermSyntax.carrier c))

theorem raw_view : (t : RT) → StatementOperands.raw (view t) = enc t
  | .App h args => by
    simp only [view, StatementOperands.raw, raw_view h]
    rfl
  | .Proj e f => by
    simp only [view, StatementOperands.raw, raw_view e]
    rfl
  | .Type c => by
    show Lean.Json.arr #[.str "Type", StatementCarriers.raw c] = .arr #[.str "Type", StatementTermSyntax.carrier c]
    rw [carrier_raw]
  | .Var _ | .Const _ | .Hole | .Ctor .. | .SpecFn .. | .Int _ | .Nat _ | .True | .False | .BTrue
  | .BFalse | .Unit | .Infix .. | .Not _ | .Neg _ | .BNot _ | .Forall .. | .Exists .. | .Let ..
  | .Ite .. | .Dite .. | .CIte .. | .CDite .. | .Match .. | .StructLit .. | .StructUpdate ..
  | .ListLit .. | .NoneLit _ => rfl

theorem depth_view : (t : RT) → StatementOperands.depth (view t) ≤ depth t
  | .App h args => by
    have := depth_view h
    simp only [view, StatementOperands.depth, depth]
    omega
  | .Proj e f => by
    have := depth_view e
    simp only [view, StatementOperands.depth, depth]
    omega
  | .Type c => by simp [view, StatementOperands.depth, depth]
  | .Var _ | .Const _ | .Hole | .Ctor .. | .SpecFn .. | .Int _ | .Nat _ | .True | .False | .BTrue
  | .BFalse | .Unit | .Infix .. | .Not _ | .Neg _ | .BNot _ | .Forall .. | .Exists .. | .Let ..
  | .Ite .. | .Dite .. | .CIte .. | .CDite .. | .Match .. | .StructLit .. | .StructUpdate ..
  | .ListLit .. | .NoneLit _ => by
    simp only [view, StatementOperands.depth]
    exact depth_pos _

theorem terms_isEmpty (xs : List RT) : (StatementTermSyntax.terms xs).isEmpty = xs.isEmpty := by
  cases xs <;> rfl

/-- The two lifts of `atomic` and `name_like` agree on every term. -/
theorem classify_view : (t : RT) → StatementOperands.classify (view t) = (isAtomic t, isNameLike t)
  | .App h args => by
    have ih := classify_view h
    simp only [view, StatementOperands.classify, ih, terms_isEmpty]
    rfl
  | .Proj e f => by
    have ih := classify_view e
    simp only [view, StatementOperands.classify, ih]
    rfl
  | .Var _ | .Const _ | .Hole | .Ctor .. | .SpecFn .. | .Int _ | .Nat _ | .True | .False | .BTrue
  | .BFalse | .Unit | .Type _ | .Infix .. | .Not _ | .Neg _ | .BNot _ | .Forall .. | .Exists .. | .Let ..
  | .Ite .. | .Dite .. | .CIte .. | .CDite .. | .Match .. | .StructLit .. | .StructUpdate ..
  | .ListLit .. | .NoneLit _ => rfl

/-- A successful independent print carries the classification of the term by `ob_term`. -/
theorem flags {t : RT} {d : Nat} (enough : depth t ≤ d) {s s' : State} {o : Output}
    (ok : (printerTerm d (enc t)).run s = .ok (o, s')) : o.atomic = isAtomic t ∧ o.nameLike = isNameLike t := by
  rw [← raw_view] at ok
  have h := StatementOperands.term_flags (view t) d (Nat.le_trans (depth_view t) enough) s s' o ok
  rw [classify_view] at h
  simp only [Prod.mk.injEq] at h
  exact h


/-! ## Binder choice and lookup -/

/-- The `while` loop of `choose` and the independent fallback search take the same steps; only
the order of the active binders differs, which `any` ignores. -/
theorem search_fresh (sc : List (Nat × String)) (k : Nat) (w : String) (z : Nat) :
    search sc k w z = fresh sc.reverse w z k := by
  induction k generalizing w z with
  | zero => rfl
  | succ k ih => simp only [search, fresh, List.any_reverse, ih]

/-- The bounded loop never runs out: the bound `scope.len() + 2` always suffices. -/
theorem search_total (sc : List (Nat × String)) (w : String) (z : Nat) :
    ∃ n after, search sc (sc.length + 2) w z = some (n, after) := by
  have h := StatementBindings.fresh_total sc.reverse w z
  rw [List.length_reverse] at h
  rw [search_fresh]
  exact h

/-- Once the loop exits, a larger iteration bound changes nothing. The bounded model is
therefore the unbounded `while` loop. -/
theorem search_stable (sc : List (Nat × String)) (k j : Nat) (w : String) (z : Nat) (r : String × Nat)
    (h : search sc k w z = some r) : search sc (k + j) w z = some r := by
  induction k generalizing w z with
  | zero => cases h
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [search] at h ⊢
    split
    next hit => rw [if_pos hit] at h; exact ih _ _ h
    next free => rw [if_neg free] at h; exact h

private theorem search_toP (out : String) (s : State) (w : String) {n : String} {after : Nat}
    (hf : fresh s.scope w s.nextZ (s.scope.length + 2) = some (n, after)) :
    search (toP out s).scope ((toP out s).scope.length + 2) w (toP out s).nextZ = some (n, after) := by
  simp only [toP, search_fresh, List.reverse_reverse, List.length_reverse]
  exact hf

/-- `choose` of `ob_term` and the independent `choose` pick the same name and counters. -/
theorem choose_sim (b : Bv) (s : State) : ∃ n s1,
    (StatementPrinter.choose (StatementTermSyntax.binder b)).run s = .ok ((b.id, n), s1) ∧
    s1.scope = s.scope ∧ ∀ out, (rchoose b).run (toP out s) = .ok (n, toP out s1) := by
  obtain ⟨id, sp⟩ := b
  cases sp with
  | Fixed x =>
    obtain ⟨n, after, hf⟩ := StatementBindings.fresh_total s.scope x s.nextZ
    refine ⟨n, {s with nextZ := after}, ?_, rfl, fun out => ?_⟩
    · conv => lhs; whnf
      rw [hf]
      rfl
    · conv => lhs; whnf
      rw [search_toP out s x hf]
      rfl
  | Witness =>
    obtain ⟨n, after, hf⟩ := StatementBindings.fresh_total s.scope ("c" ++ toString s.witness) s.nextZ
    refine ⟨n, {s with nextZ := after, witness := s.witness + 1}, ?_, rfl, fun out => ?_⟩
    · conv => lhs; whnf
      rw [hf]
      rfl
    · have hs := search_toP out {s with witness := s.witness + 1} _ hf
      conv => lhs; whnf
      dsimp only [toP] at hs ⊢
      rw [hs]
      rfl
  | MatchLet =>
    obtain ⟨n, after, hf⟩ := StatementBindings.fresh_total s.scope ("m" ++ toString s.matchLet) s.nextZ
    refine ⟨n, {s with nextZ := after, matchLet := s.matchLet + 1}, ?_, rfl, fun out => ?_⟩
    · conv => lhs; whnf
      rw [hf]
      rfl
    · have hs := search_toP out {s with matchLet := s.matchLet + 1} _ hf
      conv => lhs; whnf
      dsimp only [toP] at hs ⊢
      rw [hs]
      rfl

/-- `put_var` finds the innermost binder with the identity, as `resolve` does. -/
theorem lookup_run (id : Nat) (out : String) (s : State) :
    ((lookup id).run (toP out s)).toOption = (resolve s.scope id).map (fun b => (b.2, toP out s)) := by
  have rev : (toP out s).scope.reverse = s.scope := List.reverse_reverse _
  simp only [lookup, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
    pure, Except.pure, rev, resolve]
  cases List.find? (fun entry => entry.1 == id) s.scope <;> rfl


/-! ## Correspondence of one term -/

/-- The independent printer keeps its scope on `enc t` and the extracted arm emits
exactly its text with the same naming counters. -/
structure Agree (d : Nat) (t : RT) : Prop where
  keep : Keep (printerTerm d (enc t))
  sim : Sim (rterm t) (printerTerm d (enc t)) Output.text

/-- `put_atomic` emits the independent operand text. -/
theorem atomic_sim {d : Nat} {t : RT} (enough : depth t ≤ d) (a : Agree d t) :
    Sim (printAtomic t) (printerTerm d (enc t)) operand := by
  intro out s
  have h := a.sim
  simp only [Sim] at h
  unfold printAtomic
  cases e : (printerTerm d (enc t)).run s with
  | error err =>
    cases isAtomic t
    · simp only [Bool.false_eq_true, if_false, seqRight_eq_bind, StateT.run_bind, toOption_bind, push_run,
        toOption_ok, Option.bind_some, h, e]
      rfl
    · simp only [if_true, h, e]
      rfl
  | ok r =>
    obtain ⟨o, s'⟩ := r
    obtain ⟨fa, -⟩ := flags enough e
    cases hA : isAtomic t
    · simp only [Bool.false_eq_true, if_false, seqRight_eq_bind, StateT.run_bind, toOption_bind, push_run,
        toOption_ok, Option.bind_some, h, e, Option.map_some, Option.bind_some]
      simp [operand, fa, hA, String.append_assoc]
    · simp only [if_true, h, e, Option.map_some, toOption_ok]
      simp [operand, fa, hA]

/-! ## Simulation steps shared by the constructors -/

theorem withBinder_opt {α} (b : Nat × String) (m : M α) (s : State) :
    ((withBinder b m).run s).toOption =
      ((m.run {s with scope := b :: s.scope}).toOption.map fun (v, t) => (v, {t with scope := s.scope})) := by
  rw [StatementBindings.withBinder_run]
  cases m.run {s with scope := b :: s.scope} with
  | error e => rfl
  | ok r => rfl

/-- `put_carrier_atomic` prints the independent operand of the carrier. -/
theorem operand_carrier (c : Ty) : operand ⟨render c, StatementCarrierSource.atomic c, false⟩ = wrap c (render c) := rfl

scoped macro "run_simp" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [seqRight_eq_bind,
  StateT.run_bind, toOption_bind, push_run, rcarrier_run, carrierAtomic_run, scopePush_run, close_one_run,
  close_zero_run, toOption_ok, toOption_pure, Option.bind_some, Option.map_some, Option.map_bind,
  Option.bind_map, Option.map_map, bind_some_map, normS_run, StateT.run_pure, Function.comp_def,
  String.append_assoc, withBinder_opt, carrier_raw, operand_carrier, $extra,*])

theorem agree_leaf {d : Nat} {t : RT} {x y : String} {a n : Bool}
    (indep : printerTerm (d+1) (enc t) = pure ⟨x, a, n⟩) 
    (source : ∀ out s, ((rterm t).run (toP out s)).toOption = some ((), toP (out ++ y) s)) (same : y = x) :
    Agree (d+1) t := by
  subst same
  constructor
  · intro s
    rw [indep]
    rfl
  · intro out s
    rw [indep, source]
    rfl

theorem agree_var (d id : Nat) : Agree (d+1) (.Var id) := by
  have indep : ∀ s, ((printerTerm (d+1) (enc (.Var id))).run s).toOption =
      (resolve s.scope id).map (fun b => (⟨b.2, true, true⟩, s)) := by
    intro s
    conv => lhs; arg 1; whnf
    cases resolve s.scope id <;> rfl
  constructor
  · intro s
    rw [indep]
    cases resolve s.scope id <;> rfl
  · intro out s
    rw [indep]
    simp only [rterm, StateT.run_bind, toOption_bind, lookup_run]
    cases resolve s.scope id <;> rfl

/-- The decimal spelling written by the observer is read back by the independent printer. -/
theorem numeral_run (d : Nat) (n : Int) (s : State) :
    (printerTerm (d+1) (enc (.Int n))).run s = .ok (⟨"(" ++ toString n ++ " : " ++ "Int" ++ ")", true, false⟩, s) ∧
    (printerTerm (d+1) (enc (.Nat n))).run s = .ok (⟨"(" ++ toString n ++ " : " ++ "Nat" ++ ")", true, false⟩, s) := by
  have key : (toString n).toInt? = some n := Int.toInt?_repr n
  constructor
  · conv => lhs; whnf
    rw [key]
    simp only [beq_self_eq_true, ↓reduceIte]
    rfl
  · conv => lhs; whnf
    rw [key]
    simp only [beq_self_eq_true, ↓reduceIte]
    rfl

theorem agree_int (d : Nat) (n : Int) : Agree (d+1) (.Int n) :=
  agree_leaf (y := "(" ++ (toString n ++ " : Int)")) (funext fun s => (numeral_run d n s).1)
    (fun out s => by simp only [rterm]; run_simp []) (by simp only [String.append_assoc]; rfl)

theorem agree_nat (d : Nat) (n : Int) : Agree (d+1) (.Nat n) :=
  agree_leaf (y := "(" ++ (toString n ++ " : Nat)")) (funext fun s => (numeral_run d n s).2)
    (fun out s => by simp only [rterm]; run_simp []) (by simp only [String.append_assoc]; rfl)

theorem printAtomic_def (t : RT) :
    printAtomic t = (if isAtomic t then rterm t else push "(" *> rterm t *> push ")") := rfl

theorem agree_unary {d : Nat} {t a : RT} (op : String) (enough : depth a ≤ d) (ha : Agree d a)
    (indep : printerTerm (d+1) (enc t) = (do let v ← printerTerm d (enc a); pure ⟨op ++ operand v, false, false⟩))
    (source : rterm t = (do push op; printAtomic a)) : Agree (d+1) t := by
  have sa := atomic_sim enough ha
  rw [← normS_eq ha.keep] at indep
  simp only [Sim] at sa
  constructor
  · intro s
    rw [indep]
    run_simp []
  · intro out s
    rw [indep, source]
    run_simp [sa]

theorem agree_infix {d : Nat} (op : Operator) (a b : RT) (ea : depth a ≤ d) (eb : depth b ≤ d)
    (ha : Agree d a) (hb : Agree d b) : Agree (d+1) (.Infix op a b) := by
  have indep : printerTerm (d+1) (enc (.Infix op a b)) = (do
      let v ← printerTerm d (enc a)
      let w ← printerTerm d (enc b)
      pure ⟨operand v ++ " " ++ operator op ++ " " ++ operand w, false, false⟩) := by
    cases op <;> rfl
  have sa := atomic_sim ea ha
  have sb := atomic_sim eb hb
  rw [← normS_eq ha.keep, ← normS_eq hb.keep] at indep
  simp only [Sim] at sa sb
  constructor
  · intro s
    rw [indep]
    run_simp []
  · intro out s
    rw [indep]
    simp only [rterm, ← printAtomic_def]
    run_simp [sa, sb]

/-- `StatementPrinter.term` tells `Forall` from `Exists` with `Json`'s `==`. Lean implements that
instance without a definition the kernel can unfold, so the two evaluations it needs are a
hypothesis of the term theorem. The `#guard`s below evaluate them in the compiled code. -/
def SignTest : Prop :=
  (some (Lean.Json.str "Forall") == some (Lean.Json.str "Forall")) = true ∧
  (some (Lean.Json.str "Exists") == some (Lean.Json.str "Forall")) = false

#guard (some (Lean.Json.str "Forall") == some (Lean.Json.str "Forall")) = true
#guard (some (Lean.Json.str "Exists") == some (Lean.Json.str "Forall")) = false

theorem agree_forall {d : Nat} (sign : SignTest) (b : Bv) (c : Ty) (body : RT)
    (hc : StatementCarriers.height c ≤ d+1) (hb : Agree d body) : Agree (d+1) (.Forall b c body) := by
  have indep : printerTerm (d+1) (enc (.Forall b c body)) = (do
      let name ← StatementPrinter.choose (StatementTermSyntax.binder b)
      let k ← carrier (d+1) (StatementTermSyntax.carrier c)
      let v ← withBinder name (printerTerm d (enc body))
      pure ⟨(if (some (Lean.Json.str "Forall") == some (Lean.Json.str "Forall")) = true then "∀ " else "∃ ") ++
        name.2 ++ " : " ++ k.text ++ ", " ++ v.text, false, false⟩) := rfl
  rw [sign.1, ← normS_eq hb.keep] at indep
  have kc := StatementCarriers.carrier_agrees c (d+1) hc
  have sbody := hb.sim
  simp only [Sim] at sbody
  constructor
  · intro s
    obtain ⟨n, s1, hch, hs1, -⟩ := choose_sim b s
    rw [indep]
    run_simp [hch, kc, hs1, ↓reduceIte]
  · intro out s
    obtain ⟨n, s1, hch, hs1, hr⟩ := choose_sim b s
    rw [indep]
    simp only [rterm, if_true, openB, bind_assoc]
    run_simp [hch, kc, hs1, hr, sbody, ↓reduceIte]

theorem agree_exists {d : Nat} (sign : SignTest) (b : Bv) (c : Ty) (body : RT)
    (hc : StatementCarriers.height c ≤ d+1) (hb : Agree d body) : Agree (d+1) (.Exists b c body) := by
  have indep : printerTerm (d+1) (enc (.Exists b c body)) = (do
      let name ← StatementPrinter.choose (StatementTermSyntax.binder b)
      let k ← carrier (d+1) (StatementTermSyntax.carrier c)
      let v ← withBinder name (printerTerm d (enc body))
      pure ⟨(if (some (Lean.Json.str "Exists") == some (Lean.Json.str "Forall")) = true then "∀ " else "∃ ") ++
        name.2 ++ " : " ++ k.text ++ ", " ++ v.text, false, false⟩) := rfl
  rw [sign.2, ← normS_eq hb.keep] at indep
  have kc := StatementCarriers.carrier_agrees c (d+1) hc
  have sbody := hb.sim
  simp only [Sim] at sbody
  constructor
  · intro s
    obtain ⟨n, s1, hch, hs1, -⟩ := choose_sim b s
    rw [indep]
    run_simp [hch, kc, hs1, Bool.false_eq_true, ↓reduceIte]
  · intro out s
    obtain ⟨n, s1, hch, hs1, hr⟩ := choose_sim b s
    rw [indep]
    simp only [rterm, Bool.false_eq_true, if_false, openB, bind_assoc]
    run_simp [hch, kc, hs1, hr, sbody, Bool.false_eq_true, ↓reduceIte]

theorem agree_let {d : Nat} (b : Bv) (c : Ty) (v body : RT)
    (hc : StatementCarriers.height c ≤ d+1) (hv : Agree d v) (hb : Agree d body) : Agree (d+1) (.Let b c v body) := by
  have indep : printerTerm (d+1) (enc (.Let b c v body)) = (do
      let name ← StatementPrinter.choose (StatementTermSyntax.binder b)
      let k ← carrier (d+1) (StatementTermSyntax.carrier c)
      let x ← printerTerm d (enc v)
      let y ← withBinder name (printerTerm d (enc body))
      pure ⟨"let " ++ name.2 ++ " : " ++ k.text ++ " := " ++ x.text ++ "; " ++ y.text, false, false⟩) := rfl
  rw [← normS_eq hv.keep, ← normS_eq hb.keep] at indep
  have kc := StatementCarriers.carrier_agrees c (d+1) hc
  have sv := hv.sim
  have sbody := hb.sim
  simp only [Sim] at sv sbody
  constructor
  · intro s
    obtain ⟨n, s1, hch, hs1, -⟩ := choose_sim b s
    rw [indep]
    run_simp [hch, kc, hs1]
  · intro out s
    obtain ⟨n, s1, hch, hs1, hr⟩ := choose_sim b s
    rw [indep]
    simp only [rterm, bind_assoc]
    run_simp [hch, kc, hs1, hr, sv, sbody]

theorem agree_ite {d : Nat} (c a b : RT) (ea : depth a ≤ d) (eb : depth b ≤ d)
    (hc : Agree d c) (ha : Agree d a) (hb : Agree d b) : Agree (d+1) (.Ite c a b) := by
  have indep : printerTerm (d+1) (enc (.Ite c a b)) = (do
      let x ← printerTerm d (enc c)
      let y ← printerTerm d (enc a)
      let z ← printerTerm d (enc b)
      pure ⟨"if " ++ x.text ++ " then " ++ operand y ++ " else " ++ operand z, false, false⟩) := rfl
  have sc := hc.sim
  have sa := atomic_sim ea ha
  have sb := atomic_sim eb hb
  rw [← normS_eq hc.keep, ← normS_eq ha.keep, ← normS_eq hb.keep] at indep
  simp only [Sim] at sa sb sc
  constructor
  · intro s
    rw [indep]
    run_simp []
  · intro out s
    rw [indep]
    simp only [rterm, ← printAtomic_def]
    run_simp [sa, sb, sc]

theorem agree_dite {d : Nat} (w : Bv) (c a b : RT) (ea : depth a ≤ d) (eb : depth b ≤ d)
    (hc : Agree d c) (ha : Agree d a) (hb : Agree d b) : Agree (d+1) (.Dite w c a b) := by
  have indep : printerTerm (d+1) (enc (.Dite w c a b)) = (do
      let name ← StatementPrinter.choose (StatementTermSyntax.binder w)
      let x ← printerTerm d (enc c)
      let l ← withBinder name (printerTerm d (enc a))
      let r ← withBinder name (printerTerm d (enc b))
      pure ⟨"if " ++ name.2 ++ " : " ++ x.text ++ " then " ++ operand l ++ " else " ++ operand r, false, false⟩) := rfl
  have sc := hc.sim
  have sa := atomic_sim ea ha
  have sb := atomic_sim eb hb
  rw [← normS_eq hc.keep, ← normS_eq ha.keep, ← normS_eq hb.keep] at indep
  simp only [Sim] at sa sb sc
  constructor
  · intro s
    obtain ⟨n, s1, hch, hs1, -⟩ := choose_sim w s
    rw [indep]
    run_simp [hch, hs1]
  · intro out s
    obtain ⟨n, s1, hch, hs1, hr⟩ := choose_sim w s
    rw [indep]
    simp only [rterm, ← printAtomic_def, bind_assoc]
    run_simp [hch, hs1, hr, sa, sb, sc]

theorem agree_cite {d : Nat} (k : Ty) (c a b : RT) (hk : StatementCarriers.height k ≤ d+1)
    (ec : depth c ≤ d) (ea : depth a ≤ d) (eb : depth b ≤ d)
    (hc : Agree d c) (ha : Agree d a) (hb : Agree d b) : Agree (d+1) (.CIte k c a b) := by
  have indep : printerTerm (d+1) (enc (.CIte k c a b)) = (do
      let kk ← carrier (d+1) (StatementTermSyntax.carrier k)
      let x ← printerTerm d (enc c)
      let y ← printerTerm d (enc a)
      let z ← printerTerm d (enc b)
      pure ⟨"@ite " ++ operand kk ++ " " ++ operand x ++ " (Classical.propDecidable _) " ++ operand y ++ " " ++
        operand z, false, false⟩) := rfl
  have kc := StatementCarriers.carrier_agrees k (d+1) hk
  have sc := atomic_sim ec hc
  have sa := atomic_sim ea ha
  have sb := atomic_sim eb hb
  rw [← normS_eq hc.keep, ← normS_eq ha.keep, ← normS_eq hb.keep] at indep
  simp only [Sim] at sa sb sc
  constructor
  · intro s
    rw [indep]
    run_simp [kc]
  · intro out s
    rw [indep]
    simp only [rterm, ← printAtomic_def]
    run_simp [kc, sa, sb, sc]

theorem agree_cdite {d : Nat} (k : Ty) (w : Bv) (c a b : RT) (hk : StatementCarriers.height k ≤ d+1)
    (ec : depth c ≤ d) (hc : Agree d c) (ha : Agree d a) (hb : Agree d b) : Agree (d+1) (.CDite k w c a b) := by
  have indep : printerTerm (d+1) (enc (.CDite k w c a b)) = (do
      let name ← StatementPrinter.choose (StatementTermSyntax.binder w)
      let kk ← carrier (d+1) (StatementTermSyntax.carrier k)
      let x ← printerTerm d (enc c)
      let l ← withBinder name (printerTerm d (enc a))
      let r ← withBinder name (printerTerm d (enc b))
      pure ⟨"@dite " ++ operand kk ++ " " ++ operand x ++ " (Classical.propDecidable _) (fun " ++ name.2 ++
        " => " ++ l.text ++ ") (fun " ++ name.2 ++ " => " ++ r.text ++ ")", false, false⟩) := rfl
  have kc := StatementCarriers.carrier_agrees k (d+1) hk
  have sc := atomic_sim ec hc
  have sa := ha.sim
  have sb := hb.sim
  rw [← normS_eq hc.keep, ← normS_eq ha.keep, ← normS_eq hb.keep] at indep
  simp only [Sim] at sa sb sc
  constructor
  · intro s
    obtain ⟨n, s1, hch, hs1, -⟩ := choose_sim w s
    rw [indep]
    run_simp [hch, hs1, kc]
  · intro out s
    obtain ⟨n, s1, hch, hs1, hr⟩ := choose_sim w s
    rw [indep]
    simp only [rterm, ← printAtomic_def, bind_assoc]
    run_simp [hch, hs1, hr, kc, sa, sb, sc]

theorem agree_proj {d : Nat} (e : RT) (f : String) (ee : depth e ≤ d) (he : Agree d e) :
    Agree (d+1) (.Proj e f) := by
  have indep : printerTerm (d+1) (enc (.Proj e f)) = (do
      let v ← printerTerm d (enc e)
      pure ⟨operand v ++ "." ++ f, v.nameLike, v.nameLike⟩) := rfl
  have se := atomic_sim ee he
  rw [← normS_eq he.keep] at indep
  simp only [Sim] at se
  constructor
  · intro s
    rw [indep]
    run_simp []
  · intro out s
    rw [indep]
    simp only [rterm, ← printAtomic_def]
    run_simp [se]

theorem agree_update {d : Nat} (e : RT) (f : String) (v : RT) (ee : depth e ≤ d) (he : Agree d e)
    (hv : Agree d v) : Agree (d+1) (.StructUpdate e f v) := by
  have indep : printerTerm (d+1) (enc (.StructUpdate e f v)) = (do
      let x ← printerTerm d (enc e)
      let y ← printerTerm d (enc v)
      pure ⟨"{ " ++ operand x ++ " with " ++ f ++ " := " ++ y.text ++ " }", false, false⟩) := rfl
  have se := atomic_sim ee he
  have sv := hv.sim
  rw [← normS_eq he.keep, ← normS_eq hv.keep] at indep
  simp only [Sim] at se sv
  constructor
  · intro s
    rw [indep]
    run_simp []
  · intro out s
    rw [indep]
    simp only [rterm, ← printAtomic_def]
    run_simp [se, sv]

theorem agree_none {d : Nat} (c : Ty) (hc : StatementCarriers.height c ≤ d+1) : Agree (d+1) (.NoneLit c) := by
  have indep : printerTerm (d+1) (enc (.NoneLit c)) = (do
      let k ← carrier (d+1) (StatementTermSyntax.carrier c)
      pure ⟨"(none : Option " ++ operand k ++ ")", true, false⟩) := rfl
  have kc := StatementCarriers.carrier_agrees c (d+1) hc
  constructor
  · intro s
    rw [indep]
    run_simp [kc]
  · intro out s
    rw [indep]
    simp only [rterm]
    run_simp [kc]

theorem agree_type {d : Nat} (c : Ty) (hc : StatementCarriers.height c ≤ d+1) : Agree (d+1) (.Type c) := by
  have kc := StatementCarriers.carrier_agrees c (d+1) hc
  refine agree_leaf (x := render c) (a := StatementCarrierSource.atomic c) (n := false) ?_ (fun _ _ => rfl) rfl
  funext s
  show (carrier (d+1) (StatementTermSyntax.carrier c)).run s = _
  rw [carrier_raw, kc]
  rfl

/-! ## Lists of subterms -/

theorem intercalate_cons (sep a : String) (l : List String) :
    sep.intercalate (a :: l) = a ++ String.join (l.map (sep ++ ·)) := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => rw [String.intercalate_cons_cons, ih]; simp [String.append_assoc]

theorem terms_map : (xs : List RT) → StatementTermSyntax.terms xs = xs.map enc
  | [] => rfl
  | x :: rest => by
    show enc x :: StatementTermSyntax.terms rest = enc x :: rest.map enc
    rw [terms_map rest]

def armJ (a : Pat × RT) : Lean.Json := .arr #[StatementTermSyntax.pattern a.1, enc a.2]
def fieldJ (a : String × RT) : Lean.Json := .arr #[.str a.1, enc a.2]

theorem arms_map : (xs : List (Pat × RT)) → StatementTermSyntax.encodeArms xs = xs.map armJ
  | [] => rfl
  | (p, b) :: rest => by
    show armJ (p, b) :: StatementTermSyntax.encodeArms rest = armJ (p, b) :: rest.map armJ
    rw [arms_map rest]

theorem fields_map : (xs : List (String × RT)) → StatementTermSyntax.encodeFields xs = xs.map fieldJ
  | [] => rfl
  | (f, v) :: rest => by
    show fieldJ (f, v) :: StatementTermSyntax.encodeFields rest = fieldJ (f, v) :: rest.map fieldJ
    rw [fields_map rest]

/-- A loop over the operands emits, element by element, the texts the independent `mapM` returns. -/
theorem loop_sim {α β} (loop : Nat → List α → PM Unit) (g : α → PM Unit) (e : α → Lean.Json)
    (f : Lean.Json → M β) (w : β → String)
    (nil : ∀ k, loop k [] = pure ())
    (cons : ∀ k x rest, loop (k+1) (x :: rest) = (do g x; loop (k+1+1) rest)) :
    ∀ (xs : List α) (k : Nat), (∀ x ∈ xs, Sim (g x) (f (e x)) w ∧ Keep (f (e x))) →
      Sim (loop (k+1) xs) ((xs.map e).mapM f) (fun ys => String.join (ys.map w)) ∧ Keep ((xs.map e).mapM f)
  | [], k, _ => by
    refine ⟨fun out s => ?_, fun s => rfl⟩
    rw [nil]
    simp only [List.map_nil, List.mapM_nil, StateT.run_pure, toOption_pure, Option.map_some, String.join_nil,
      String.append_empty]
  | x :: rest, k, hx => by
    obtain ⟨sx, kx⟩ := hx x List.mem_cons_self
    obtain ⟨sr, kr⟩ := loop_sim loop g e f w nil cons rest (k+1) (fun y m => hx y (List.mem_cons_of_mem _ m))
    have hm : ((x :: rest).map e).mapM f =
        (do let b ← normS (f (e x)); let bs ← normS ((rest.map e).mapM f); pure (b :: bs)) := by
      rw [normS_eq kx, normS_eq kr, List.map_cons, List.mapM_cons]
    simp only [Sim] at sx sr
    refine ⟨fun out s => ?_, fun s => ?_⟩
    · rw [cons, hm]
      run_simp [sx, sr, List.map_cons, String.join_cons]
    · rw [hm]
      run_simp []

theorem agree_app {d : Nat} (h : RT) (args : List RT) (hh : Agree d h)
    (hargs : ∀ a ∈ args, depth a ≤ d ∧ Agree d a) : Agree (d+1) (.App h args) := by
  have indep : printerTerm (d+1) (enc (.App h args)) = (do
      let v ← printerTerm d (enc h)
      let vs ← (StatementTermSyntax.terms args).mapM (printerTerm d)
      pure ⟨String.intercalate " " (v.text :: vs.map operand), vs.isEmpty && v.atomic, false⟩) := rfl
  have lp := loop_sim (fun _ => StatementTermSource.forApp) (fun a => StatementTermSource.forApp [a]) enc
    (printerTerm d) (fun v => " " ++ operand v) (fun _ => rfl)
    (by intro k x rest; simp only [StatementTermSource.forApp, bind_assoc, bind_pure_unit])
    args 0 (by
      intro a mem
      obtain ⟨ea, ha⟩ := hargs a mem
      have sa := atomic_sim ea ha
      simp only [Sim] at sa
      refine ⟨fun out s => ?_, ha.keep⟩
      simp only [StatementTermSource.forApp, ← printAtomic_def, bind_pure_unit]
      run_simp [sa])
  have sh := hh.sim
  simp only [Sim] at sh
  rw [terms_map, ← normS_eq hh.keep, ← normS_eq lp.2] at indep
  have sl := lp.1
  simp only [Sim] at sl
  constructor
  · intro s
    rw [indep]
    run_simp []
  · intro out s
    rw [indep]
    simp only [rterm]
    run_simp [sh, sl, intercalate_cons, List.map_map]

open Lean Elab Term in
/-- The private pattern printer of `StatementPrinter`, named without editing that file. -/
local elab "statement_printer_pattern" : term => do
  let exported := `NativeProof.StatementPrinter.pattern
  let hidden := Name.mkNum (privateHeader ++ `audit.NativeProof.StatementPrinter) 0 ++ exported
  let env ← getEnv
  if env.contains exported then return mkConst exported
  if env.contains hidden then return mkConst hidden
  throwError "StatementPrinter.pattern is missing"

def printerPattern : Lean.Json → M (String × Option (Nat × String)) := statement_printer_pattern

theorem agree_match {d : Nat} (sc : RT) (arms : List (Pat × RT)) (es : depth sc ≤ d) (hs : Agree d sc)
    (harms : ∀ a ∈ arms, depth a.2 ≤ d ∧ Agree d a.2) : Agree (d+1) (.Match sc arms) := by
  obtain ⟨f, indep, arm⟩ : ∃ f : Lean.Json → M String,
      printerTerm (d+1) (enc (.Match sc arms)) = (do
        let v ← printerTerm d (enc sc)
        let xs ← (StatementTermSyntax.encodeArms arms).mapM f
        pure ⟨"match " ++ operand v ++ " with" ++ String.join xs, false, false⟩) ∧
      ∀ p body, f (armJ (p, body)) = (do
        let (pat, binder) ← printerPattern (StatementTermSyntax.pattern p)
        let v ← match binder with
          | some b => withBinder b (printerTerm d (enc body))
          | none => printerTerm d (enc body)
        pure (" | " ++ pat ++ " => " ++ operand v)) := ⟨_, rfl, fun _ _ => rfl⟩
  have lp := loop_sim (fun _ => StatementTermSource.forMatch) (fun a => StatementTermSource.forMatch [a]) armJ
    f (fun x => x) (fun _ => rfl)
    (by
      intro k ⟨p, body⟩ rest
      cases p with
      | Some ob => cases ob <;> simp only [StatementTermSource.forMatch, bind_assoc, bind_pure_unit, pure_bind]
      | _ => simp only [StatementTermSource.forMatch, bind_assoc, bind_pure_unit, pure_bind])
    arms 0 (by
      intro ⟨p, body⟩ mem
      obtain ⟨eb, hb⟩ := harms _ mem
      have sb := atomic_sim eb hb
      simp only [Sim] at sb
      have fa := arm p body
      rw [← normS_eq hb.keep] at fa
      cases p with
      | Some ob =>
        cases ob with
        | some b =>
          have pe : printerPattern (StatementTermSyntax.pattern (.Some (some b))) = (do
              let nb ← StatementPrinter.choose (StatementTermSyntax.binder b); pure ("some " ++ nb.2, some nb)) := rfl
          rw [pe] at fa
          simp only [bind_assoc, pure_bind] at fa
          refine ⟨fun out s => ?_, fun s => ?_⟩
          · obtain ⟨n, s1, hch, hs1, hr⟩ := choose_sim b s
            rw [fa]
            simp only [StatementTermSource.forMatch, openB, ← printAtomic_def, bind_assoc, pure_bind, bind_pure_unit]
            run_simp [hch, hs1, hr, sb]
          · obtain ⟨n, s1, hch, hs1, -⟩ := choose_sim b s
            rw [fa]
            run_simp [hch, hs1]
        | none =>
          have pe : printerPattern (StatementTermSyntax.pattern (.Some none)) = pure ("some _", none) := rfl
          rw [pe] at fa
          simp only [pure_bind] at fa
          refine ⟨fun out s => ?_, fun s => ?_⟩
          · rw [fa]
            simp only [StatementTermSource.forMatch, ← printAtomic_def, bind_assoc, pure_bind, bind_pure_unit]
            run_simp [sb]
          · rw [fa]
            run_simp []
      | None =>
        have pe : printerPattern (StatementTermSyntax.pattern .None) = pure ("none", none) := rfl
        rw [pe] at fa
        simp only [pure_bind] at fa
        refine ⟨fun out s => ?_, fun s => ?_⟩
        · rw [fa]
          simp only [StatementTermSource.forMatch, ← printAtomic_def, bind_assoc, pure_bind, bind_pure_unit]
          run_simp [sb]
        · rw [fa]
          run_simp []
      | Ctor m t v =>
        have pe : printerPattern (StatementTermSyntax.pattern (.Ctor m t v)) =
            pure ("MakotoPkg.m_" ++ m ++ ".T_" ++ t ++ ".v_" ++ v, none) := rfl
        rw [pe] at fa
        simp only [pure_bind] at fa
        refine ⟨fun out s => ?_, fun s => ?_⟩
        · rw [fa]
          simp only [StatementTermSource.forMatch, ← printAtomic_def, bind_assoc, pure_bind, bind_pure_unit]
          run_simp [sb]
        · rw [fa]
          run_simp []
      | Wild =>
        have pe : printerPattern (StatementTermSyntax.pattern .Wild) = pure ("_", none) := rfl
        rw [pe] at fa
        simp only [pure_bind] at fa
        refine ⟨fun out s => ?_, fun s => ?_⟩
        · rw [fa]
          simp only [StatementTermSource.forMatch, ← printAtomic_def, bind_assoc, pure_bind, bind_pure_unit]
          run_simp [sb]
        · rw [fa]
          run_simp [])
  have ss := atomic_sim es hs
  simp only [Sim] at ss
  rw [arms_map, ← normS_eq hs.keep, ← normS_eq lp.2] at indep
  have sl := lp.1
  simp only [Sim] at sl
  constructor
  · intro s
    rw [indep]
    run_simp []
  · intro out s
    rw [indep]
    simp only [rterm, ← printAtomic_def]
    run_simp [ss, sl, List.map_id']
