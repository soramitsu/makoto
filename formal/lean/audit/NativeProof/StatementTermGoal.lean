import audit.NativeProof.StatementTerms
import audit.NativeProof.StatementFrame

set_option linter.unusedSimpArgs false

/-! The remaining list constructors, every term, and the goal statement.

`StatementTerms` relates each arm of the generated model of the printer in `ob_term.mkt` to the
independent printer. This module finishes the term induction and composes it with the extracted
statement frame, so that the frame's `p.open`, `p.carrier` and `p.term` calls are the generated
model's operations rather than parameters. The results are about these Lean models: every
modeled printer state, sufficient fuel and `SignTest`. Their correspondence with the Makoto source
rests on the extractors, and with the compiled program on more. -/

namespace NativeProof.StatementTerms
open StatementPrinter StatementCarrierSource StatementOperandRules
open StatementTermSource (Printer PM Bv Pat push scopePush close lookup search openB
  printAtomic isAtomic isNameLike carrierAtomic)
open StatementTermSource renaming term → rterm, carrier → rcarrier, choose → rchoose

theorem agree_struct {d : Nat} (c : Ty) (fields : List (String × RT)) (hc : StatementCarriers.height c ≤ d+1)
    (hf : ∀ a ∈ fields, Agree d a.2) : Agree (d+1) (.StructLit c fields) := by
  obtain ⟨f, indep, item⟩ : ∃ f : Lean.Json → M String,
      printerTerm (d+1) (enc (.StructLit c fields)) = (do
        let fs ← (StatementTermSyntax.encodeFields fields).mapM f
        let k ← carrier (d+1) (StatementTermSyntax.carrier c)
        pure ⟨"(" ++ (if fs.isEmpty then "{}" else "{ " ++ ", ".intercalate fs ++ " }") ++ " : " ++ k.text ++ ")",
          true, false⟩) ∧
      ∀ name v, f (fieldJ (name, v)) = (do let o ← printerTerm d (enc v); pure (name ++ " := " ++ o.text)) :=
    ⟨_, rfl, fun _ _ => rfl⟩
  have kc := StatementCarriers.carrier_agrees c (d+1) hc
  rw [fields_map] at indep
  cases fields with
  | nil =>
    constructor
    · intro s
      rw [indep]
      run_simp [kc, List.map_nil, List.mapM_nil, List.isEmpty_nil, ↓reduceIte]
    · intro out s
      rw [indep]
      simp only [rterm, List.isEmpty_nil, ↓reduceIte]
      run_simp [kc, List.map_nil, List.mapM_nil, List.isEmpty_nil, ↓reduceIte]
  | cons x rest =>
    obtain ⟨name, v⟩ := x
    have lp := loop_sim StatementTermSource.forStructLit (fun a => StatementTermSource.forStructLit 1 [a]) fieldJ f
      (", " ++ ·) (fun _ => rfl)
      (by
        intro k ⟨n, y⟩ r
        simp only [StatementTermSource.forStructLit, Nat.zero_lt_succ, ↓reduceIte, bind_assoc, bind_pure_unit])
      rest 0 (by
        intro ⟨n, y⟩ mem
        have hy := hf _ (List.mem_cons_of_mem _ mem)
        have fy := item n y
        rw [← normS_eq hy.keep] at fy
        have sy := hy.sim
        simp only [Sim] at sy
        refine ⟨fun out s => ?_, fun s => ?_⟩
        · rw [fy]
          simp only [StatementTermSource.forStructLit, Nat.zero_lt_succ, ↓reduceIte, bind_pure_unit]
          run_simp [sy]
        · rw [fy]
          run_simp [])
    have hv := hf _ List.mem_cons_self
    have fv := item name v
    rw [List.map_cons, List.mapM_cons, fv, ← normS_eq hv.keep, ← normS_eq lp.2] at indep
    have sv := hv.sim
    have sl := lp.1
    simp only [Sim] at sv sl
    constructor
    · intro s
      rw [indep]
      run_simp [kc, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    · intro out s
      rw [indep]
      simp only [rterm, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, StatementTermSource.forStructLit,
        Nat.lt_irrefl, bind_assoc, pure_bind]
      run_simp [kc, sv, sl, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, intercalate_cons, Option.bind_assoc]

theorem agree_list {d : Nat} (c : Ty) (xs : List RT) (hc : StatementCarriers.height c ≤ d+1)
    (hx : ∀ a ∈ xs, Agree d a) : Agree (d+1) (.ListLit c xs) := by
  have indep : printerTerm (d+1) (enc (.ListLit c xs)) = (do
      let vs ← (StatementTermSyntax.terms xs).mapM (printerTerm d)
      let k ← carrier (d+1) (StatementTermSyntax.carrier c)
      pure ⟨"([" ++ ", ".intercalate (vs.map Output.text) ++ "] : List " ++ operand k ++ ")", true, false⟩) := rfl
  have kc := StatementCarriers.carrier_agrees c (d+1) hc
  rw [terms_map] at indep
  cases xs with
  | nil =>
    constructor
    · intro s
      rw [indep]
      run_simp [kc, List.map_nil, List.mapM_nil]
    · intro out s
      rw [indep]
      simp only [rterm, StatementTermSource.forListLit]
      run_simp [kc, List.map_nil, List.mapM_nil, String.intercalate_nil, String.append_empty, String.empty_append]
      all_goals rfl
  | cons x rest =>
    have lp := loop_sim StatementTermSource.forListLit (fun a => StatementTermSource.forListLit 1 [a]) enc
      (printerTerm d) (fun o => ", " ++ o.text) (fun _ => rfl)
      (by
        intro k y r
        simp only [StatementTermSource.forListLit, Nat.zero_lt_succ, ↓reduceIte, bind_assoc, bind_pure_unit])
      rest 0 (by
        intro y mem
        have hy := hx y (List.mem_cons_of_mem _ mem)
        have sy := hy.sim
        simp only [Sim] at sy
        refine ⟨fun out s => ?_, hy.keep⟩
        simp only [StatementTermSource.forListLit, Nat.zero_lt_succ, ↓reduceIte, bind_pure_unit]
        run_simp [sy])
    have hxx := hx x List.mem_cons_self
    rw [List.map_cons, List.mapM_cons, ← normS_eq hxx.keep, ← normS_eq lp.2] at indep
    have sx := hxx.sim
    have sl := lp.1
    simp only [Sim] at sx sl
    constructor
    · intro s
      rw [indep]
      run_simp [kc]
    · intro out s
      rw [indep]
      simp only [rterm, StatementTermSource.forListLit, Nat.lt_irrefl, ↓reduceIte, bind_assoc, pure_bind]
      run_simp [kc, sx, sl, List.map_cons, intercalate_cons, List.map_map]

/-! ## Every term -/

theorem depthList_mem {x : RT} : {xs : List RT} → x ∈ xs → depth x ≤ depthList xs
  | _ :: _, .head _ => by simp only [depthList]; omega
  | _ :: _, .tail _ m => by have := depthList_mem m; simp only [depthList]; omega

theorem depthArms_mem {a : Pat × RT} : {xs : List (Pat × RT)} → a ∈ xs → depth a.2 ≤ depthArms xs
  | (_, _) :: _, .head _ => by simp only [depthArms]; omega
  | (_, _) :: _, .tail _ m => by have := depthArms_mem m; simp only [depthArms]; omega

theorem depthFields_mem {a : String × RT} : {xs : List (String × RT)} → a ∈ xs → depth a.2 ≤ depthFields xs
  | (_, _) :: _, .head _ => by simp only [depthFields]; omega
  | (_, _) :: _, .tail _ m => by have := depthFields_mem m; simp only [depthFields]; omega

/-- Every term with enough fuel: the independent printer keeps its scope and the
Makoto printer appends exactly the independent text with the same naming counters, failing exactly
when it fails. -/
theorem agree (sign : SignTest) (d : Nat) : ∀ t : RT, depth t ≤ d → Agree d t := by
  induction d with
  | zero => intro t h; have := depth_pos t; omega
  | succ d ih =>
    intro t h
    cases t with
    | Var id => exact agree_var d id
    | Const x => exact agree_leaf (x := x) (a := true) (n := true) rfl (fun _ _ => rfl) rfl
    | Hole => exact agree_leaf (x := "_") (a := true) (n := false) rfl (fun _ _ => rfl) rfl
    | Ctor m ty v =>
      exact agree_leaf (x := "MakotoPkg.m_" ++ m ++ ".T_" ++ ty ++ ".v_" ++ v) (a := true) (n := true) rfl (fun _ _ => rfl) rfl
    | SpecFn m n => exact agree_leaf (x := "MakotoPkg.m_" ++ m ++ ".sf_" ++ StatementOperandTextSource.specSpelling n) (a := true) (n := true) rfl (fun _ _ => rfl) rfl
    | Int n => exact agree_int d n
    | Nat n => exact agree_nat d n
    | True => exact agree_leaf (x := "True") (a := true) (n := false) rfl (fun _ _ => rfl) rfl
    | False => exact agree_leaf (x := "False") (a := true) (n := false) rfl (fun _ _ => rfl) rfl
    | BTrue => exact agree_leaf (x := "true") (a := true) (n := false) rfl (fun _ _ => rfl) rfl
    | BFalse => exact agree_leaf (x := "false") (a := true) (n := false) rfl (fun _ _ => rfl) rfl
    | Unit => exact agree_leaf (x := "()") (a := true) (n := false) rfl (fun _ _ => rfl) rfl
    | «Type» c => exact agree_type c (by simpa [depth] using h)
    | App f args =>
      simp only [depth] at h
      exact agree_app f args (ih f (by omega))
        (fun a m => have := depthList_mem m; ⟨by omega, ih a (by omega)⟩)
    | Infix op a b =>
      simp only [depth] at h
      exact agree_infix op a b (by omega) (by omega) (ih a (by omega)) (ih b (by omega))
    | Not a => simp only [depth] at h; exact agree_unary "¬" (by omega) (ih a (by omega)) rfl rfl
    | Neg a => simp only [depth] at h; exact agree_unary "-" (by omega) (ih a (by omega)) rfl rfl
    | BNot a => simp only [depth] at h; exact agree_unary "!" (by omega) (ih a (by omega)) rfl rfl
    | Forall b c body =>
      simp only [depth] at h
      exact agree_forall sign b c body (by omega) (ih body (by omega))
    | Exists b c body =>
      simp only [depth] at h
      exact agree_exists sign b c body (by omega) (ih body (by omega))
    | Let b c v body =>
      simp only [depth] at h
      exact agree_let b c v body (by omega) (ih v (by omega)) (ih body (by omega))
    | Ite c a b =>
      simp only [depth] at h
      exact agree_ite c a b (by omega) (by omega) (ih c (by omega)) (ih a (by omega)) (ih b (by omega))
    | Dite w c a b =>
      simp only [depth] at h
      exact agree_dite w c a b (by omega) (by omega) (ih c (by omega)) (ih a (by omega)) (ih b (by omega))
    | CIte k c a b =>
      simp only [depth] at h
      exact agree_cite k c a b (by omega) (by omega) (by omega) (by omega)
        (ih c (by omega)) (ih a (by omega)) (ih b (by omega))
    | CDite k w c a b =>
      simp only [depth] at h
      exact agree_cdite k w c a b (by omega) (by omega) (ih c (by omega)) (ih a (by omega)) (ih b (by omega))
    | Match sc arms =>
      simp only [depth] at h
      exact agree_match sc arms (by omega) (ih sc (by omega))
        (fun a m => have := depthArms_mem m; ⟨by omega, ih _ (by omega)⟩)
    | Proj e f => simp only [depth] at h; exact agree_proj e f (by omega) (ih e (by omega))
    | StructLit c fields =>
      simp only [depth] at h
      exact agree_struct c fields (by omega) (fun a m => have := depthFields_mem m; ih _ (by omega))
    | StructUpdate e f v =>
      simp only [depth] at h
      exact agree_update e f v (by omega) (ih e (by omega)) (ih v (by omega))
    | ListLit c xs =>
      simp only [depth] at h
      exact agree_list c xs (by omega) (fun a m => have := depthList_mem m; ih a (by omega))
    | NoneLit c => exact agree_none c (by simpa [depth] using h)

/-- The term theorem without the scope bookkeeping: from every modeled printer state `toP out s`,
the generated model of `put_term` appends the independent text and reaches the corresponding
independent state, or both fail, given `SignTest` and enough fuel. -/
theorem term_agrees (sign : SignTest) (t : RT) (d : Nat) (enough : depth t ≤ d) (out : String) (s : State) :
    ((rterm t).run (toP out s)).toOption =
      (((printerTerm d (enc t)).run s).toOption.map fun (o, s') => ((), toP (out ++ o.text) s')) := by
  have a := agree sign d t enough
  rw [a.sim out s]
  conv => rhs; rw [← a.keep s]
  rw [Option.map_map]
  rfl

/-! ## The goal statement -/

/-- A printer call run on an empty buffer: the text it appends, with the buffer restored.
`isolate_append` shows that the call on the shared buffer appends exactly this text and
reaches the same state, which is how the statement frame reads `out ++ (← printTerm h)`. -/
def isolate (x : PM Unit) : PM String := fun p =>
  (x {p with out := ""}).map fun r => (r.2.out, {r.2 with out := p.out})

theorem toOption_map {ε α β} (f : α → β) (x : Except ε α) : (x.map f).toOption = x.toOption.map f := by
  cases x <;> rfl

theorem toOption_run' {α} (x : PM α) (p : Printer) : (x.run' p).toOption = (x.run p).toOption.map Prod.fst := by
  show (Except.map _ (x p)).toOption = (x p).toOption.map Prod.fst
  cases x p <;> rfl

theorem toOption_run'_indep {α} (x : M α) (s : State) : (x.run' s).toOption = (x.run s).toOption.map Prod.fst := by
  show (Except.map _ (x s)).toOption = (x s).toOption.map Prod.fst
  cases x s <;> rfl

/-- A value-returning operation that leaves the buffer alone and tracks the independent
state exactly. -/
def SimV {α β} (r : PM α) (m : M β) (rel : β → α) : Prop :=
  ∀ out s, (r.run (toP out s)).toOption = ((m.run s).toOption.map fun (b, s') => (rel b, toP out s'))

theorem isolate_simV {α} {r : PM Unit} {m : M α} {w : α → String} (h : Sim r m w) (k : Keep m) :
    SimV (isolate r) m w := by
  intro out s
  have e := h "" s
  show ((r (toP "" s)).map _).toOption = _
  rw [toOption_map]
  change (r.run (toP "" s)).toOption.map _ = _
  rw [e]
  conv => rhs; rw [← k s]
  simp only [Option.map_map, Function.comp_def, String.empty_append]
  rfl

theorem term_simV (sign : SignTest) (t : RT) (d : Nat) (enough : depth t ≤ d) :
    SimV (isolate (rterm t)) (printerTerm d (enc t)) Output.text :=
  have a := agree sign d t enough
  isolate_simV a.sim a.keep

theorem carrier_sim (c : Ty) (fuel : Nat) (enough : StatementCarriers.height c ≤ fuel) :
    Sim (rcarrier c) (carrier fuel (StatementTermSyntax.carrier c)) Output.text := by
  have kc := StatementCarriers.carrier_agrees c fuel enough
  intro out s
  rw [carrier_raw, kc, rcarrier_run]
  rfl

theorem carrier_keep (c : Ty) (fuel : Nat) (enough : StatementCarriers.height c ≤ fuel) :
    Keep (carrier fuel (StatementTermSyntax.carrier c)) := by
  have kc := StatementCarriers.carrier_agrees c fuel enough
  intro s
  rw [carrier_raw, kc]
  rfl

theorem carrier_simV (c : Ty) (fuel : Nat) (enough : StatementCarriers.height c ≤ fuel) :
    SimV (isolate (rcarrier c)) (carrier fuel (StatementTermSyntax.carrier c)) Output.text :=
  isolate_simV (carrier_sim c fuel enough) (carrier_keep c fuel enough)

/-- On the shared buffer, a call appends exactly the text that `isolate` returns and reaches the
state that `isolate` reaches. -/
theorem isolate_append {α} {r : PM Unit} {m : M α} {w : α → String} (h : Sim r m w) (k : Keep m)
    (out : String) (s : State) :
    (r.run (toP out s)).toOption =
      ((isolate r).run (toP out s)).toOption.map fun (text, p) => ((), {p with out := p.out ++ text}) := by
  rw [h out s, isolate_simV h k out s]
  rw [← k s]
  simp only [Option.map_map, Function.comp_def]
  rfl

/-- `put_term` and `put_carrier` on the statement buffer, as the frame extraction reads them. -/
theorem term_in_place (sign : SignTest) (t : RT) (d : Nat) (enough : depth t ≤ d) (out : String) (s : State) :
    ((rterm t).run (toP out s)).toOption =
      ((isolate (rterm t)).run (toP out s)).toOption.map fun (text, p) => ((), {p with out := p.out ++ text}) :=
  have a := agree sign d t enough
  isolate_append a.sim a.keep out s

theorem carrier_in_place (c : Ty) (fuel : Nat) (enough : StatementCarriers.height c ≤ fuel) (out : String)
    (s : State) :
    ((rcarrier c).run (toP out s)).toOption =
      ((isolate (rcarrier c)).run (toP out s)).toOption.map fun (text, p) => ((), {p with out := p.out ++ text}) :=
  isolate_append (carrier_sim c fuel enough) (carrier_keep c fuel enough) out s

theorem mapM_simV {α β γ} (r : γ → PM α) (e : γ → Lean.Json) (m : Lean.Json → M β) (rel : β → α) :
    ∀ xs : List γ, (∀ x ∈ xs, SimV (r x) (m (e x)) rel) → SimV (xs.mapM r) ((xs.map e).mapM m) (List.map rel)
  | [], _ => fun _ _ => rfl
  | x :: rest, h => by
    have hx := h x List.mem_cons_self
    have hr := mapM_simV r e m rel rest (fun y mem => h y (List.mem_cons_of_mem _ mem))
    intro out s
    simp only [SimV] at hx hr
    simp only [List.map_cons, List.mapM_cons, StateT.run_bind, toOption_bind, hx, hr, Option.bind_map,
      Option.map_bind, Function.comp_def, StateT.run_pure, toOption_pure, Option.bind_some, Option.map_some,
      Option.map_map, bind_some_map]

/-- The goal statement of `ob_term`, with the extracted frame's name, carrier and term operations
instantiated by the generated model, prints the independent statement and binder names,
and fails exactly when the independent printer fails. -/
theorem goal_agrees (sign : SignTest) (fuel : Nat) (bs : List (Bv × Ty)) (hs : List RT) (claim : RT)
    (carriers : ∀ b ∈ bs, StatementCarriers.height b.2 ≤ fuel) (premises : ∀ h ∈ hs, depth h ≤ fuel)
    (conclusion : depth claim ≤ fuel) :
    ((StatementFrameSource.run openB (fun c => isolate (rcarrier c)) (fun t => isolate (rterm t)) bs hs
        claim).run' Printer.new).toOption =
      (printGoal fuel (bs.map StatementTermSyntax.declaration) (hs.map enc) (enc claim)).toOption := by
  obtain ⟨g, hg, gdecl⟩ : ∃ g : Lean.Json → M (String × String),
      printGoal fuel (bs.map StatementTermSyntax.declaration) (hs.map enc) (enc claim) = (do
        let binders ← (bs.map StatementTermSyntax.declaration).mapM g
        let premises ← (hs.map enc).mapM (printerTerm fuel)
        let result ← printerTerm fuel (enc claim)
        pure (frame binders (premises.map Output.text) result.text, binders.map Prod.fst) : M _).run' {} ∧
      ∀ b c, g (StatementTermSyntax.declaration (b, c)) = (do
        let name ← StatementPrinter.choose (StatementTermSyntax.binder b)
        modify fun s => {s with scope := name :: s.scope}
        let k ← carrier fuel (StatementTermSyntax.carrier c)
        pure (name.2, k.text)) := ⟨_, rfl, fun _ _ => rfl⟩
  have decls := mapM_simV (StatementFrame.declaration openB (fun c => isolate (rcarrier c)))
    StatementTermSyntax.declaration g id bs (by
      intro ⟨b, c⟩ mem out s
      have kc := carrier_simV c fuel (carriers _ mem)
      simp only [SimV] at kc
      obtain ⟨n, s1, hch, hs1, hr⟩ := choose_sim b s
      rw [gdecl]
      simp only [StatementFrame.declaration, openB, bind_assoc, pure_bind]
      simp only [StateT.run_bind, toOption_bind, hch, hr, scopePush_run, StateT.run_modify, StateT.run_pure,
        toOption_ok, toOption_pure, Option.bind_some, kc, Option.bind_map, Option.map_bind, Function.comp_def,
        Option.map_map, bind_some_map, id])
  have asms := mapM_simV (fun t => isolate (rterm t)) enc (printerTerm fuel) Output.text hs
    (fun h m => term_simV sign h fuel (premises h m))
  have concl := term_simV sign claim fuel conclusion
  simp only [SimV] at decls asms concl
  rw [StatementFrame.run_agrees, hg, toOption_run', toOption_run'_indep, show Printer.new = toP "" {} from rfl]
  simp only [StateT.run_bind, toOption_bind, decls, asms, concl, StateT.run_pure, toOption_pure,
    Option.bind_map, Option.map_bind, Function.comp_def, Option.bind_some, Option.map_some, Option.map_map,
    bind_some_map, List.map_id_fun, id_eq]

end NativeProof.StatementTerms
