import audit.NativeProof.StatementTermGoal

set_option linter.unusedSimpArgs false

/-! The limit of nested calls in the printer of `ob_term.mkt`.

Every function of the printer takes a number that falls with each nested call. At zero it sets
the failure flag, and `statement` then refuses the whole goal. `limited` and its companions in
`StatementTermSource` keep that number, `term` leaves it out. This module shows that the limit
never changes a text: a run that ends with `limited` ends in the same state with `term`
(`limited_text`), also for a complete goal (`goal_limited`). A term that is shallow enough for
the limit is printed as without it (`limited_total`). -/

namespace NativeProof.StatementTermLimit
open StatementTermSource StatementCarrierSource StatementTerms

/-! ## Runs that end -/

/-- Every run of `x` that ends is a run of `y`. -/
structure Le {α} (x y : PM α) : Prop where
  run : ∀ p r, x p = Except.ok r → y p = Except.ok r

theorem le_refl {α} (x : PM α) : Le x x := ⟨fun _ _ h => h⟩

theorem le_spent {α} (y : PM α) : Le spent y := ⟨fun _ _ h => by cases h⟩

theorem le_bind {α β} {x y : PM α} {f g : α → PM β} (hx : Le x y) (hf : ∀ a, Le (f a) (g a)) :
    Le (x >>= f) (y >>= g) := by
  refine ⟨fun p r h => ?_⟩
  change Except.bind (x p) (fun s => f s.1 s.2) = Except.ok r at h
  show Except.bind (y p) (fun s => g s.1 s.2) = Except.ok r
  cases hr : x p with
  | error e => rw [hr] at h; cases h
  | ok s =>
    rw [hr] at h
    rw [hx.run p s hr]
    exact (hf s.1).run s.2 r h

theorem le_seqRight {α β} {x y : PM α} {f g : PM β} (hx : Le x y) (hf : Le f g) :
    Le (x *> f) (y *> g) := le_bind hx fun _ => hf

theorem le_ite {α} {c : Prop} [Decidable c] {a b x y : PM α} (h : Le a x) (k : Le b y) :
    Le (if c then a else b) (if c then x else y) := by
  split
  · exact h
  · exact k

/-- `x` ends from no state. -/
def Never {α} (x : PM α) : Prop := ∀ p r, x p ≠ Except.ok r

theorem never_spent {α} : Never (spent : PM α) := fun _ _ h => by cases h

theorem never_bind {α β} {x : PM α} (f : α → PM β) (h : Never x) : Never (x >>= f) := by
  intro p r e
  change Except.bind (x p) (fun s => f s.1 s.2) = Except.ok r at e
  cases hr : x p with
  | error _ => rw [hr] at e; cases e
  | ok s => exact h p s hr

theorem never_after {α β} {x : PM α} {f : α → PM β} (h : ∀ a, Never (f a)) : Never (x >>= f) := by
  intro p r e
  change Except.bind (x p) (fun s => f s.1 s.2) = Except.ok r at e
  cases hr : x p with
  | error _ => rw [hr] at e; cases e
  | ok s => rw [hr] at e; exact h s.1 s.2 r e

theorem never_ite {α} {c : Prop} [Decidable c] {x y : PM α} (h : Never x) (k : Never y) :
    Never (if c then x else y) := by
  split
  · exact h
  · exact k

theorem le_never {α} {x y : PM α} (h : Never x) : Le x y := ⟨fun p r e => absurd e (h p r)⟩

/-! ## Carriers -/

theorem le_carrier (fuel : Nat) (c : Ty) : Le (limitedCarrier fuel c) (carrier c) := by
  unfold limitedCarrier
  cases h : write fuel c with
  | none => exact le_spent _
  | some s =>
    rw [StatementCarriers.limited_text fuel c s h]
    exact le_refl _

theorem le_carrierAtomic : (fuel : Nat) → (c : Ty) → Le (limitedCarrierAtomic fuel c) (carrierAtomic c)
  | 0, _ => le_spent _
  | fuel + 1, c => by
    unfold limitedCarrierAtomic carrierAtomic
    simp only [writeAtomic, wrap]
    cases h : write fuel c with
    | none => split <;> exact le_spent _
    | some s =>
      rw [StatementCarriers.limited_text fuel c s h]
      split <;> exact le_refl _

/-! ## Loops -/

theorem le_each {α} (f : Nat → α → PM Unit) (g : Nat → List α → PM Unit) (h : Nat → α → PM Unit)
    (nil : ∀ k, g k [] = pure ())
    (cons : ∀ k x rest, g k (x :: rest) = (do h k x; g (k + 1) rest)) :
    ∀ (xs : List α) (k : Nat), (∀ k, ∀ x ∈ xs, Le (f k x) (h k x)) → Le (each f k xs) (g k xs)
  | [], k, _ => by rw [nil]; exact le_refl _
  | x :: rest, k, e => by
    rw [cons]
    exact le_bind (e k x List.mem_cons_self) fun _ =>
      le_each f g h nil cons rest (k + 1) fun j y m => e j y (List.mem_cons_of_mem _ m)

/-! ## The two classifiers

A classifier that reaches the limit answers `false`, and the text then gets parentheses. The
printer descends into the same operands with less room, so such a run never ends. -/

theorem name_limit : (n : Nat) → (t : Term) → isNameLike t = true → limitedNameLike n t = false →
    ∀ m, m ≤ n → Never (limited m t)
  | 0, _, _, _, m, h => by
    obtain rfl : m = 0 := by omega
    exact never_spent
  | n + 1, .Proj e f, yes, no, m, h => by
    cases m with
    | zero => exact never_spent
    | succ m =>
      simp only [isNameLike] at yes
      simp only [limitedNameLike] at no
      simp only [limited]
      refine never_bind _ ?_
      cases m with
      | zero => exact never_spent
      | succ m =>
        have deep := name_limit n e yes no m (by omega)
        simp only [limitedOperand]
        exact never_ite deep (never_bind _ (never_after fun _ => deep))
  | _ + 1, .Var _, _, no, _, _ | _ + 1, .Const _, _, no, _, _ | _ + 1, .Ctor .., _, no, _, _
  | _ + 1, .SpecFn .., _, no, _, _ => by simp [limitedNameLike] at no
  | _ + 1, .Hole, yes, _, _, _ | _ + 1, .Int _, yes, _, _, _ | _ + 1, .Nat _, yes, _, _, _
  | _ + 1, .True, yes, _, _, _ | _ + 1, .False, yes, _, _, _ | _ + 1, .BTrue, yes, _, _, _
  | _ + 1, .BFalse, yes, _, _, _ | _ + 1, .Unit, yes, _, _, _ | _ + 1, .Type _, yes, _, _, _
  | _ + 1, .App .., yes, _, _, _ | _ + 1, .Infix .., yes, _, _, _ | _ + 1, .Not _, yes, _, _, _
  | _ + 1, .Neg _, yes, _, _, _ | _ + 1, .BNot _, yes, _, _, _ | _ + 1, .Forall .., yes, _, _, _
  | _ + 1, .Exists .., yes, _, _, _ | _ + 1, .Let .., yes, _, _, _ | _ + 1, .Ite .., yes, _, _, _
  | _ + 1, .Dite .., yes, _, _, _ | _ + 1, .CIte .., yes, _, _, _ | _ + 1, .CDite .., yes, _, _, _
  | _ + 1, .Match .., yes, _, _, _ | _ + 1, .StructLit .., yes, _, _, _
  | _ + 1, .StructUpdate .., yes, _, _, _ | _ + 1, .ListLit .., yes, _, _, _
  | _ + 1, .NoneLit _, yes, _, _, _ => by simp [isNameLike] at yes

/-- A limited classifier never answers `true` for a term that the classifier refuses. -/
theorem name_sound : (n : Nat) → (t : Term) → limitedNameLike n t = true → isNameLike t = true
  | 0, _, h => by simp [limitedNameLike] at h
  | n + 1, t, h => by
    cases t with
    | Proj e f => exact name_sound n e h
    | _ => first | rfl | (simp [limitedNameLike] at h)

theorem atomic_sound : (n : Nat) → (t : Term) → limitedAtomic n t = true → isAtomic t = true
  | 0, _, h => by simp [limitedAtomic] at h
  | n + 1, t, h => by
    cases t with
    | App f args =>
      simp only [limitedAtomic, Bool.and_eq_true] at h
      simp only [isAtomic, Bool.and_eq_true]
      exact ⟨h.1, atomic_sound n f h.2⟩
    | Proj e f => exact name_sound n e h
    | _ => exact h

theorem atomic_limit (n : Nat) (t : Term) (yes : isAtomic t = true) (no : limitedAtomic n t = false) :
    ∀ m, m ≤ n → Never (limited m t) := by
  induction n generalizing t with
  | zero =>
    intro m h
    obtain rfl : m = 0 := by omega
    exact never_spent
  | succ n ih =>
    intro m h
    cases m with
    | zero => exact never_spent
    | succ m =>
      cases t with
      | App f args =>
        simp only [isAtomic, Bool.and_eq_true] at yes
        simp only [limitedAtomic, yes.1, Bool.true_and] at no
        simp only [limited]
        exact never_bind _ (ih f yes.2 no m (by omega))
      | Proj e f =>
        simp only [isAtomic] at yes
        simp only [limitedAtomic] at no
        simp only [limited]
        refine never_bind _ ?_
        cases m with
        | zero => exact never_spent
        | succ m =>
          have deep := name_limit n e yes no m (by omega)
          simp only [limitedOperand]
          exact never_ite deep (never_bind _ (never_after fun _ => deep))
      | _ => simp [limitedAtomic, isAtomic] at yes no <;> simp [yes] at no

/-! ## The printer -/

/-- What the induction on the limit gives for each function. -/
structure Below (n : Nat) : Prop where
  term : ∀ t, Le (limited n t) (term t)
  binding : ∀ t, Le (limitedBinding n t) (StatementTermSource.term t)
  cases : ∀ s arms, Le (limitedMatch n s arms) (StatementTermSource.term (.Match s arms))
  struct : ∀ c fields, Le (limitedStruct n c fields) (StatementTermSource.term (.StructLit c fields))
  update : ∀ e f v, Le (limitedUpdate n e f v) (StatementTermSource.term (.StructUpdate e f v))
  list : ∀ c xs, Le (limitedList n c xs) (StatementTermSource.term (.ListLit c xs))
  none : ∀ c, Le (limitedNone n c) (StatementTermSource.term (.NoneLit c))
  operand : ∀ t, Le (limitedOperand n t) (printAtomic t)

theorem below_operand {n : Nat} (h : ∀ t, Le (limited n t) (term t)) (t : Term) :
    Le (limitedOperand (n + 1) t) (printAtomic t) := by
  simp only [limitedOperand, printAtomic]
  cases l : limitedAtomic (n + 1) t with
  | true =>
    rw [atomic_sound (n + 1) t l]
    simp only [if_true]
    exact h t
  | false =>
    cases a : isAtomic t with
    | true => exact le_never (never_bind _ (never_after fun _ => atomic_limit (n + 1) t a l n (by omega)))
    | false =>
      simp only [Bool.false_eq_true, if_false]
      exact le_seqRight (le_seqRight (le_refl _) (h t)) (le_refl _)

/-- Close a goal `Le x y` for two lines of the same calls. -/
syntax "le_step" ident : tactic
macro_rules
  | `(tactic| le_step $b) => `(tactic| first
    | exact Below.term $b _
    | exact Below.operand $b _
    | exact le_carrier _ _
    | exact le_carrierAtomic _ _
    | exact le_refl _
    | apply le_bind
    | apply le_seqRight
    | apply le_ite
    | intro _)

theorem below (n : Nat) : Below n := by
  induction n with
  | zero =>
    constructor <;> intros <;> exact le_spent _
  | succ n b =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, below_operand b.term⟩
    · intro t
      cases t with
      | App h args =>
        simp only [limited, term]
        refine le_bind (b.term h) fun _ => ?_
        refine le_each _ (fun _ => forApp) (fun _ a => do push " "; printAtomic a) (fun _ => rfl) ?_ args 0 ?_
        · intro k x rest
          simp only [forApp, ← printAtomic_def, bind_assoc]
        · intro k x _
          repeat' le_step b
      | Match s arms => simp only [limited]; exact b.cases s arms
      | StructLit c fields => simp only [limited]; exact b.struct c fields
      | StructUpdate e f v => simp only [limited]; exact b.update e f v
      | ListLit c xs => simp only [limited]; exact b.list c xs
      | NoneLit c => simp only [limited]; exact b.none c
      | Forall _ _ _ => simp only [limited]; exact b.binding _
      | Exists _ _ _ => simp only [limited]; exact b.binding _
      | Let _ _ _ _ => simp only [limited]; exact b.binding _
      | Ite _ _ _ => simp only [limited]; exact b.binding _
      | Dite _ _ _ _ => simp only [limited]; exact b.binding _
      | CIte _ _ _ _ => simp only [limited]; exact b.binding _
      | CDite _ _ _ _ _ => simp only [limited]; exact b.binding _
      | _ =>
        simp only [limited, term, ← printAtomic_def]
        repeat' le_step b
    · intro t
      cases t with
      | Forall | Exists | Let | Ite | Dite | CIte | CDite =>
        simp only [limitedBinding, term, ← printAtomic_def]
        repeat' le_step b
      | _ => exact le_spent _
    · intro s arms
      simp only [limitedMatch, term, ← printAtomic_def]
      refine le_bind (le_refl _) fun _ => le_bind (b.operand s) fun _ => le_bind (le_refl _) fun _ => ?_
      refine le_each _ (fun _ => forMatch) (fun _ a => forMatch [a]) (fun _ => rfl) ?_ arms 0 ?_
      · intro k ⟨p, body⟩ rest
        cases p with
        | Some ob => cases ob <;> simp only [forMatch, bind_assoc, bind_pure_unit, pure_bind]
        | _ => simp only [forMatch, bind_assoc, bind_pure_unit, pure_bind]
      · intro k ⟨p, body⟩ _
        cases p with
        | Some ob =>
          cases ob <;> simp only [forMatch, ← printAtomic_def, bind_assoc, bind_pure_unit, pure_bind] <;>
            repeat' le_step b
        | _ =>
          simp only [forMatch, ← printAtomic_def, bind_assoc, bind_pure_unit, pure_bind]
          repeat' le_step b
    · intro c fields
      simp only [limitedStruct, term]
      refine le_bind (le_refl _) fun _ => le_bind (le_ite (le_refl _) ?_) fun _ => ?_
      · refine le_seqRight (le_seqRight (le_refl _) ?_) (le_refl _)
        refine le_each _ forStructLit (fun k (f, v) => do
          (if k > 0 then (push ", ") else pure ())
          push f
          push " := "
          StatementTermSource.term v) (fun _ => rfl) ?_ fields 0 ?_
        · intro k ⟨f, v⟩ rest
          simp only [forStructLit, bind_assoc]
        · intro k ⟨f, v⟩ _
          repeat' le_step b
      · repeat' le_step b
    · intro e f v
      simp only [limitedUpdate, term, ← printAtomic_def]
      repeat' le_step b
    · intro c xs
      simp only [limitedList, term]
      refine le_bind (le_refl _) fun _ => le_bind ?_ fun _ => ?_
      · refine le_each _ forListLit (fun k x => do
          (if k > 0 then (push ", ") else pure ())
          StatementTermSource.term x) (fun _ => rfl) ?_ xs 0 ?_
        · intro k x rest
          simp only [forListLit, bind_assoc]
        · intro k x _
          repeat' le_step b
      · repeat' le_step b
    · intro c
      simp only [limitedNone, term]
      repeat' le_step b

/-- The limit of nested calls never changes the text of a term, the names or the counters. -/
theorem limited_text (fuel : Nat) (t : Term) (p : Printer) (r : Unit × Printer)
    (done : limited fuel t p = Except.ok r) : term t p = Except.ok r := ((below fuel).term t).run p r done

/-! ## A whole goal -/

theorem le_isolate {x y : PM Unit} (h : Le x y) : Le (isolate x) (isolate y) := by
  refine ⟨fun p r e => ?_⟩
  unfold isolate at e ⊢
  cases hr : x {p with out := ""} with
  | error _ => rw [hr] at e; cases e
  | ok s => rw [hr] at e; rw [h.run _ _ hr]; exact e

theorem le_foldlM {σ α} {f g : σ → α → PM σ} (h : ∀ s a, Le (f s a) (g s a)) :
    ∀ (xs : List α) (s : σ), Le (xs.foldlM f s) (xs.foldlM g s)
  | [], _ => le_refl _
  | a :: xs, s => by
    simp only [List.foldlM_cons]
    exact le_bind (h s a) fun s' => le_foldlM h xs s'

theorem le_premises {f g : Term → PM String} (h : ∀ t, Le (f t) (g t)) (indent : String) :
    ∀ (hs : List Term) (k : Nat) (out : String),
      Le (StatementFrameSource.premises f indent hs k out) (StatementFrameSource.premises g indent hs k out)
  | [], _, _ => le_refl _
  | t :: rest, k, out => by
    simp only [StatementFrameSource.premises]
    exact le_bind (h t) fun s => le_premises h indent rest _ _

/-- When `statement` ends without the failure flag, its text and names are those of the printer
without a limit, to which `goal_agrees` applies. -/
theorem goal_limited (fuel : Nat) (bs : List (Bv × Ty)) (hs : List Term) (claim : Term)
    (p : Printer) (r : (String × List String) × Printer)
    (done : StatementFrameSource.run openB (fun c => isolate (limitedCarrier fuel c))
      (fun t => isolate (limited fuel t)) bs hs claim p = Except.ok r) :
    StatementFrameSource.run openB (fun c => isolate (carrier c)) (fun t => isolate (term t)) bs hs claim p =
      Except.ok r := by
  refine Le.run ?_ p r done
  have carriers : ∀ (s : String × List String) (d : Bv × Ty),
      Le (StatementFrameSource.binder openB (fun c => isolate (limitedCarrier fuel c)) s d)
        (StatementFrameSource.binder openB (fun c => isolate (carrier c)) s d) := by
    intro ⟨out, names⟩ ⟨b, c⟩
    simp only [StatementFrameSource.binder]
    exact le_bind (le_refl _) fun _ => le_bind (le_isolate (le_carrier fuel c)) fun _ => le_refl _
  have terms := fun t => le_isolate ((below fuel).term t)
  simp only [StatementFrameSource.run]
  have rest : ∀ indent out, Le (StatementFrameSource.premises (fun t => isolate (limited fuel t)) indent hs 0 out)
      (StatementFrameSource.premises (fun t => isolate (term t)) indent hs 0 out) :=
    fun indent out => le_premises terms indent hs 0 out
  refine le_ite ?_ ?_
  · refine le_bind (le_foldlM carriers bs _) fun a => le_bind (le_refl _) fun y => ?_
    exact le_bind (rest _ _) fun _ => le_bind (terms claim) fun _ => le_refl _
  · refine le_bind (le_refl _) fun y => ?_
    exact le_bind (rest _ _) fun _ => le_bind (terms claim) fun _ => le_refl _

/-! ## Terms within the limit -/

theorem name_total (n : Nat) (t : Term) (enough : depth t ≤ n) : limitedNameLike n t = isNameLike t := by
  induction n generalizing t with
  | zero => have := depth_pos t; omega
  | succ n ih =>
    cases t with
    | Proj e f =>
      simp only [depth] at enough
      simp only [limitedNameLike, isNameLike]
      exact ih e (by omega)
    | _ => rfl

theorem atomic_total (n : Nat) (t : Term) (enough : depth t ≤ n) : limitedAtomic n t = isAtomic t := by
  induction n generalizing t with
  | zero => have := depth_pos t; omega
  | succ n ih =>
    cases t with
    | App f args =>
      simp only [depth] at enough
      simp only [limitedAtomic, isAtomic]
      rw [ih f (by omega)]
    | Proj e f =>
      simp only [depth] at enough
      simp only [limitedAtomic, isAtomic]
      exact name_total n e (by omega)
    | _ => rfl

theorem operand_total (n : Nat) (t : Term) (enough : depth t ≤ n + 1) (same : limited n t = term t) :
    limitedOperand (n + 1) t = printAtomic t := by
  simp only [limitedOperand, printAtomic, atomic_total (n + 1) t enough, same]

theorem carrier_total (fuel : Nat) (c : Ty) (enough : 2 * StatementCarriers.height c ≤ fuel + 1) :
    limitedCarrier fuel c = carrier c := by
  unfold limitedCarrier
  rw [StatementCarriers.limited_total fuel c enough]
  rfl

theorem carrierAtomic_total (fuel : Nat) (c : Ty) (enough : 2 * StatementCarriers.height c ≤ fuel + 1) :
    limitedCarrierAtomic (fuel + 1) c = carrierAtomic c := by
  unfold limitedCarrierAtomic carrierAtomic
  simp only [writeAtomic, wrap]
  rw [StatementCarriers.limited_total fuel c enough]
  split <;> rfl

theorem each_total {α} (f : Nat → α → PM Unit) (g : Nat → List α → PM Unit) (h : Nat → α → PM Unit)
    (nil : ∀ k, g k [] = pure ())
    (cons : ∀ k x rest, g k (x :: rest) = (do h k x; g (k + 1) rest)) :
    ∀ (xs : List α) (k : Nat), (∀ k, ∀ x ∈ xs, f k x = h k x) → each f k xs = g k xs
  | [], k, _ => by rw [nil]; rfl
  | x :: rest, k, e => by
    rw [cons, each, e k x List.mem_cons_self,
      each_total f g h nil cons rest (k + 1) fun j y m => e j y (List.mem_cons_of_mem _ m)]

theorem total (d : Nat) : ∀ t : Term, depth t ≤ d → ∀ n, 3 * d < n → limited n t = term t := by
  induction d with
  | zero => intro t h; have := depth_pos t; omega
  | succ d ih =>
    intro t h n room
    obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
    have T : ∀ t, depth t ≤ d → ∀ k, 3 * d < k → limited k t = term t := ih
    have O : ∀ t, depth t ≤ d → ∀ k, 3 * d + 1 < k → limitedOperand k t = printAtomic t := by
      intro t e k r
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact operand_total j t (by omega) (T t e j (by omega))
    have C : ∀ c, StatementCarriers.height c ≤ d + 1 → ∀ k, 3 * d < k → limitedCarrier k c = carrier c :=
      fun c e k r => carrier_total k c (by omega)
    have A : ∀ c, StatementCarriers.height c ≤ d + 1 → ∀ k, 3 * d + 1 < k →
        limitedCarrierAtomic k c = carrierAtomic c := by
      intro c e k r
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact carrierAtomic_total j c (by omega)
    cases t with
    | Var | Const | Hole | Ctor | SpecFn | Int | Nat | True | False | BTrue | BFalse | Unit =>
      simp only [limited, term]
    | «Type» c =>
      simp only [depth] at h
      simp only [limited, term, C c h q (by omega)]
    | App f args =>
      simp only [depth] at h
      simp only [limited, term, T f (by omega) q (by omega)]
      refine congrArg (bind (term f)) (funext fun _ => ?_)
      refine each_total _ (fun _ => forApp) (fun _ a => do push " "; printAtomic a) (fun _ => rfl) ?_ args 0 ?_
      · intro k x rest
        simp only [forApp, ← printAtomic_def, bind_assoc]
      · intro k x mem
        have := depthList_mem mem
        simp only [O x (by omega) q (by omega)]
    | Infix op a b =>
      simp only [depth] at h
      simp only [limited, term, ← printAtomic_def, O a (by omega) q (by omega), O b (by omega) q (by omega)]
    | Not a | Neg a | BNot a =>
      simp only [depth] at h
      simp only [limited, term, ← printAtomic_def, O a (by omega) q (by omega)]
    | Proj e f =>
      simp only [depth] at h
      simp only [limited, term, ← printAtomic_def, O e (by omega) q (by omega)]
    | Forall b c body | Exists b c body =>
      simp only [depth] at h
      obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
      simp only [limited, limitedBinding, term, C c (by omega) j (by omega), T body (by omega) j (by omega)]
    | Let b c v body =>
      simp only [depth] at h
      obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
      simp only [limited, limitedBinding, term, C c (by omega) j (by omega), T v (by omega) j (by omega),
        T body (by omega) j (by omega)]
    | Ite c a b | Dite _ c a b =>
      simp only [depth] at h
      obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
      simp only [limited, limitedBinding, term, ← printAtomic_def, T c (by omega) j (by omega),
        O a (by omega) j (by omega), O b (by omega) j (by omega)]
    | CIte k c a b =>
      simp only [depth] at h
      obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
      simp only [limited, limitedBinding, term, ← printAtomic_def, A k (by omega) j (by omega),
        O c (by omega) j (by omega), O a (by omega) j (by omega), O b (by omega) j (by omega)]
    | CDite k w c a b =>
      simp only [depth] at h
      obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
      simp only [limited, limitedBinding, term, ← printAtomic_def, A k (by omega) j (by omega),
        O c (by omega) j (by omega), T a (by omega) j (by omega), T b (by omega) j (by omega)]
    | Match s arms =>
      simp only [depth] at h
      obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
      simp only [limited, limitedMatch, term, ← printAtomic_def, O s (by omega) j (by omega)]
      refine congrArg (bind _) (funext fun _ => congrArg (bind _) (funext fun _ => congrArg (bind _) (funext fun _ => ?_)))
      refine each_total _ (fun _ => forMatch) (fun _ a => forMatch [a]) (fun _ => rfl) ?_ arms 0 ?_
      · intro k ⟨p, body⟩ rest
        cases p with
        | Some ob => cases ob <;> simp only [forMatch, bind_assoc, bind_pure_unit, pure_bind]
        | _ => simp only [forMatch, bind_assoc, bind_pure_unit, pure_bind]
      · intro k ⟨p, body⟩ mem
        have := depthArms_mem mem
        have same := O body (by simp only at this; omega) j (by omega)
        cases p with
        | Some ob =>
          cases ob <;> simp only [forMatch, ← printAtomic_def, bind_assoc, bind_pure_unit, pure_bind, same]
        | _ => simp only [forMatch, ← printAtomic_def, bind_assoc, bind_pure_unit, pure_bind, same]
    | StructLit c fields =>
      simp only [depth] at h
      obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
      have loop : each (fun k (f, v) => do
          (if k > 0 then (push ", ") else pure ())
          push f
          push " := "
          limited j v) 0 fields = forStructLit 0 fields := by
        refine each_total _ forStructLit (fun k (f, v) => do
          (if k > 0 then (push ", ") else pure ())
          push f
          push " := "
          StatementTermSource.term v) (fun _ => rfl) ?_ fields 0 ?_
        · intro k ⟨f, v⟩ rest
          simp only [forStructLit, bind_assoc]
        · intro k ⟨f, v⟩ mem
          have := depthFields_mem mem
          simp only [T v (by simp only at this; omega) j (by omega)]
      simp only [limited, limitedStruct, term, C c (by omega) j (by omega), loop]
    | StructUpdate e f v =>
      simp only [depth] at h
      obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
      simp only [limited, limitedUpdate, term, ← printAtomic_def, O e (by omega) j (by omega),
        T v (by omega) j (by omega)]
    | ListLit c xs =>
      simp only [depth] at h
      obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
      have loop : each (fun k x => do
          (if k > 0 then (push ", ") else pure ())
          limited j x) 0 xs = forListLit 0 xs := by
        refine each_total _ forListLit (fun k x => do
          (if k > 0 then (push ", ") else pure ())
          StatementTermSource.term x) (fun _ => rfl) ?_ xs 0 ?_
        · intro k x rest
          simp only [forListLit, bind_assoc]
        · intro k x mem
          have := depthList_mem mem
          simp only [T x (by omega) j (by omega)]
      simp only [limited, limitedList, term, A c (by omega) j (by omega), loop]
    | NoneLit c =>
      simp only [depth] at h
      obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
      simp only [limited, limitedNone, term, A c (by omega) j (by omega)]

/-- Every term with less than a third of the limit in depth is printed as without a limit.
`statement` starts with `DEPTH`, which is 20000. -/
theorem limited_total (fuel : Nat) (t : Term) (enough : 3 * depth t < fuel) : limited fuel t = term t :=
  total (depth t) t (Nat.le_refl _) fuel enough

end NativeProof.StatementTermLimit
