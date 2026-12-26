import TopComposition

/-! Relational execution of the wrapper programs. A handler may have several
outcomes, or none. The deterministic evaluator is the special case of a
functional handler. Simulation runs from the first program to the second:
every outcome of the first has a related permitted outcome of the second. -/
namespace NiuePay.TopControl.Behaviors
open Relation
set_option autoImplicit false
set_option maxHeartbeats 6000000
variable {α β : Type} {R : α → β → Prop}

abbrev Handler (α : Type) := String → List Nat → World α → Outcome α → Prop
abbrev Invoke (α : Type) := Op → List Nat → World α → Outcome α → Prop

def Eval (invoke : Invoke α) : Tree → Frame α → Outcome α → Prop
  | .ret a b, f, o => o = .ok f.world (val f a) (val f b)
  | .propagate, f, o => o = .thrown f.world f.fault
  | .stop, f, o => o = .stop f.world
  | .outside reason, _, o => o = .outside reason
  | .reset t, f, o => Eval invoke t {f with world.see := -1} o
  | .write r x t, f, o => Eval invoke t {f with world := f.world.write r (val f x)} o
  | .test x y n, f, o => if val f x = 0 then Eval invoke n f o else Eval invoke y f o
  | .call op args y n, f, o => ∃ r, invoke op (args.map (val f)) f.world r ∧
    match r with
    | .ok w a b => Eval invoke y {f with world := w, answers := f.answers ++ [(a,b)]} o
    | .thrown w e => Eval invoke n {f with world := w, fault := e} o
    | .stop w => o = .stop w
    | .outside why => o = .outside why
  | .advance b t, f, o => Eval invoke t {f with world := increment b f.world} o
  | .unmatched t, f, o => Eval invoke t f o
  | .discard _, _, o => o = .outside .pending

def calls (inner : Proc → List Nat → World α → Outcome α → Prop) (ext : Handler α) : Invoke α
  | .inner callee => inner callee
  | .outer name => ext name

def Run (p : Program) (ext : Handler α) : Nat → Proc → List Nat → World α → Outcome α → Prop
  | 0, _, _, _, o => o = .outside .depth
  | fuel+1, proc, args, world, o => Eval (calls (Run p ext fuel) ext) (p proc) {world, args} o

/-! ### The deterministic evaluator is the functional case -/

theorem eval_graph {rel : Invoke α} {fn : TopControl.Invoke α}
    (graph : ∀ op args w o, rel op args w o ↔ o = fn op args w) (t : Tree) (f : Frame α)
    (o : Outcome α) : Eval rel t f o ↔ o = eval fn t f := by
  induction t generalizing f with
  | ret | propagate | stop | outside | discard => exact Iff.rfl
  | reset _ ih | write _ _ _ ih | advance _ _ ih | unmatched _ ih => exact ih _
  | test x y n ih jh =>
    simp only [Eval,eval]
    split
    · exact jh _
    · exact ih _
  | call op args y n ih jh =>
    simp only [Eval,eval,graph,exists_eq_left]
    cases fn op (args.map (val f)) f.world with
    | ok => exact ih _
    | thrown => exact jh _
    | stop | outside => exact Iff.rfl

theorem run_graph {rel : Handler α} {fn : TopControl.Handler α}
    (graph : ∀ f args w o, rel f args w o ↔ o = fn f args w) (p : Program) (depth : Nat)
    (proc : Proc) (args : List Nat) (w : World α) (o : Outcome α) :
    Run p rel depth proc args w o ↔ o = run p fn depth proc args w := by
  induction depth generalizing proc args w o with
  | zero => exact Iff.rfl
  | succ d ih =>
    rw [Run,run]
    apply eval_graph
    intro op xs v r
    cases op with
    | inner callee => exact ih callee xs v r
    | outer name => exact graph name xs v r

/-! ### Progress -/

theorem eval_total {invoke : Invoke α} (total : ∀ op args w, ∃ o, invoke op args w o)
    (t : Tree) (f : Frame α) : ∃ o, Eval invoke t f o := by
  induction t generalizing f with
  | ret | propagate | stop | outside | discard => exact ⟨_,rfl⟩
  | reset _ ih | write _ _ _ ih | advance _ _ ih | unmatched _ ih => exact ih _
  | test x y n ih jh =>
    simp only [Eval]
    split
    · exact jh _
    · exact ih _
  | call op args y n ih jh =>
    obtain ⟨r,hr⟩ := total op (args.map (val f)) f.world
    cases r with
    | ok w a b =>
      obtain ⟨o,ho⟩ := ih {f with world := w, answers := f.answers ++ [(a,b)]}
      exact ⟨o,_,hr,ho⟩
    | thrown w e =>
      obtain ⟨o,ho⟩ := jh {f with world := w, fault := e}
      exact ⟨o,_,hr,ho⟩
    | stop | outside => exact ⟨_,_,hr,rfl⟩

theorem run_total {ext : Handler α} (total : ∀ f args w, ∃ o, ext f args w o) (p : Program)
    (depth : Nat) (proc : Proc) (args : List Nat) (w : World α) :
    ∃ o, Run p ext depth proc args w o := by
  induction depth generalizing proc args w with
  | zero => exact ⟨_,rfl⟩
  | succ d ih =>
    apply eval_total
    intro op xs v
    cases op with
    | inner callee => exact ih callee xs v
    | outer name => exact total name xs v

/-! ### Exposing the unmatched path changes no outcome -/

theorem eval_expose (invoke : Invoke α) (t : Tree) (f : Frame α) (o : Outcome α) :
    Eval invoke (expose t) f o ↔ Eval invoke t f o := by
  induction t generalizing f o with
  | ret | propagate | stop | outside | discard => exact Iff.rfl
  | reset _ ih | write _ _ _ ih | unmatched _ ih => exact ih _ _
  | advance b t ih =>
    cases b
    · by_cases h : f.world.reg .enc = 2 <;> simp [Eval,expose,ih,val,increment,h]
    · exact ih _ _
  | test x y n ih jh =>
    simp only [expose,Eval]
    split
    · exact jh _ _
    · exact ih _ _
  | call op args y n ih jh =>
    simp only [expose,Eval]
    refine exists_congr fun r => and_congr_right fun _ => ?_
    cases r with
    | ok => exact ih _ _
    | thrown => exact jh _ _
    | stop | outside => exact Iff.rfl

theorem run_expose (p : Program) (ext : Handler α) (depth : Nat) (proc : Proc)
    (args : List Nat) (w : World α) (o : Outcome α) :
    Run (exposed p) ext depth proc args w o ↔ Run p ext depth proc args w o := by
  induction depth generalizing proc args w o with
  | zero => exact Iff.rfl
  | succ d ih =>
    have same : calls (Run (exposed p) ext d) ext = calls (Run p ext d) ext := by
      funext op xs v r
      cases op with
      | inner callee => exact propext (ih callee xs v r)
      | outer => rfl
    rw [Run,Run,same]
    exact eval_expose _ _ _ _

/-- The unrestricted relation of the patched C wrappers is that of Sail. -/
theorem patched_unrestricted (ext : Handler α) (depth : Nat) (proc : Proc) (args : List Nat)
    (w : World α) (o : Outcome α) :
    Run patched ext depth proc args w o ↔ Run sail ext depth proc args w o := by
  rw [patched_eq]
  exact run_expose sail ext depth proc args w o

/-! ### Forward simulation -/

def Matched (R : α → β → Prop) (o : Outcome α) (one : Outcome β → Prop) : Prop :=
  ∃ q, one q ∧ Result R o q

theorem evaluate {left : Invoke α} {right : Invoke β}
    (step : ∀ op args c s, State R c s → ∀ o, left op args c o → Matched R o (right op args s))
    (tree : Tree) {c s} (h : Local R c s) (o : Outcome α) (run : Eval left tree c o) :
    Matched R o (Eval right tree s) := by
  induction tree generalizing c s with
  | ret x y => cases run; exact ⟨_,rfl,by rw [h.read x,h.read y]; exact .ok h.state _ _⟩
  | propagate => cases run; exact ⟨_,rfl,by rw [h.fault]; exact .thrown h.state _⟩
  | stop => cases run; exact ⟨_,rfl,.stop h.state⟩
  | outside | discard => cases run; exact ⟨_,rfl,.outside _⟩
  | reset t ih =>
    have h' : Local R {c with world.see := -1} {s with world.see := -1} :=
      ⟨⟨h.state.regs,rfl,h.state.aux⟩,h.args,h.answers,h.fault⟩
    exact ih h' run
  | write r x t ih =>
    simp only [Eval,h.read x] at run ⊢
    have h' : Local R {c with world := c.world.write r (val s x)}
        {s with world := s.world.write r (val s x)} :=
      ⟨h.state.write _ _,h.args,h.answers,h.fault⟩
    exact ih h' run
  | advance b t ih =>
    have h' : Local R {c with world := increment b c.world} {s with world := increment b s.world} :=
      ⟨h.state.advance _,h.args,h.answers,h.fault⟩
    exact ih h' run
  | unmatched t ih => exact ih h run
  | test x y n yes no =>
    simp only [Eval,h.read x] at run ⊢
    by_cases z : val s x = 0
    · simp only [if_pos z] at run ⊢; exact no h run
    · simp only [if_neg z] at run ⊢; exact yes h run
  | call op args y n yes no =>
    obtain ⟨r,called,rest⟩ := run
    rw [show val c = val s from funext h.read] at called
    obtain ⟨q,permitted,related⟩ := step op _ _ _ h.state r called
    cases related with
    | @ok u v live a b =>
      have h' : Local R {c with world := u, answers := c.answers ++ [(a,b)]}
          {s with world := v, answers := s.answers ++ [(a,b)]} :=
        ⟨live,h.args,congrArg (· ++ [(a,b)]) h.answers,h.fault⟩
      obtain ⟨z,hz,rel⟩ := yes h' rest
      exact ⟨z,⟨_,permitted,hz⟩,rel⟩
    | @thrown u v live e =>
      have h' : Local R {c with world := u, fault := e} {s with world := v, fault := e} :=
        ⟨live,h.args,h.answers,rfl⟩
      obtain ⟨z,hz,rel⟩ := no h' rest
      exact ⟨z,⟨_,permitted,hz⟩,rel⟩
    | stop live => cases rest; exact ⟨_,⟨_,permitted,rfl⟩,.stop live⟩
    | outside why => cases rest; exact ⟨_,⟨_,permitted,rfl⟩,.outside why⟩

def Handles (R : α → β → Prop) (left : Handler α) (right : Handler β) :=
  ∀ f args c s, State R c s → ∀ o, left f args c o → Matched R o (right f args s)

theorem programs {left : Handler α} {right : Handler β} (h : Handles R left right)
    (p : Program) (depth : Nat) (proc : Proc) (args : List Nat) {c s} (related : State R c s)
    (o : Outcome α) (run : Run p left depth proc args c o) :
    Matched R o (Run p right depth proc args s) := by
  induction depth generalizing proc args c s o with
  | zero => cases run; exact ⟨_,rfl,.outside .depth⟩
  | succ d ih =>
    refine evaluate (c := {world := c, args}) (s := {world := s, args}) ?_ _
      ⟨related,rfl,rfl,rfl⟩ o run
    intro op xs u v live r called
    cases op with
    | inner child => exact ih child xs live r called
    | outer name => exact h name xs u v live r called

/-! ### Finite and infinite sequences of steps -/

abbrev Step (α : Type) := World α → Outcome α → Prop

/-- The outcomes of at most `n` steps, ending at the first one that is not
an ordinary return. -/
inductive Steps (one : Step α) : Nat → World α → List (Outcome α) → Prop
  | nil (w) : Steps one 0 w []
  | more {n w next a b os} (head : one w (.ok next a b)) (tail : Steps one n next os) :
      Steps one (n+1) w (.ok next a b :: os)
  | last {n w o} (head : one w o) (ends : ∀ next a b, o ≠ .ok next a b) : Steps one (n+1) w [o]

def Simulates (R : α → β → Prop) (first : Step α) (second : Step β) :=
  ∀ c s, State R c s → ∀ o, first c o → Matched R o (second s)

theorem history {first : Step α} {second : Step β} (sim : Simulates R first second) {n : Nat}
    {c : World α} {os : List (Outcome α)} (run : Steps first n c os) {s : World β}
    (related : State R c s) : ∃ qs, Steps second n s qs ∧ Trace R os qs := by
  induction run generalizing s with
  | nil => exact ⟨[],.nil _,.nil⟩
  | @more n w next a b os head tail ih =>
    obtain ⟨q,hq,rel⟩ := sim _ _ related _ head
    cases rel with
    | ok live a b =>
      obtain ⟨qs,run,trace⟩ := ih live
      exact ⟨_,.more hq run,.cons (.ok live a b) trace⟩
  | last head ends =>
    obtain ⟨q,hq,rel⟩ := sim _ _ related _ head
    refine ⟨[q],.last hq ?_,.cons rel .nil⟩
    rintro next a b rfl
    cases rel with
    | ok => exact ends _ _ _ rfl

/-- An execution that never stops, throws or meets a boundary. -/
def Forever (one : Step α) (w : Nat → World α) (out : Nat → Nat × Nat) :=
  ∀ n, one (w n) (.ok (w (n+1)) (out n).1 (out n).2)

theorem forever {first : Step α} {second : Step β} (sim : Simulates R first second)
    {c : Nat → World α} {out : Nat → Nat × Nat} (run : Forever first c out) {s : World β}
    (related : State R (c 0) s) :
    ∃ t : Nat → World β, t 0 = s ∧ Forever second t out ∧ ∀ n, State R (c n) (t n) := by
  have next : ∀ n (x : {x : World β // State R (c n) x}), ∃ y : {y : World β // State R (c (n+1)) y},
      second x.1 (.ok y.1 (out n).1 (out n).2) := by
    intro n x
    obtain ⟨q,hq,rel⟩ := sim _ _ x.2 _ (run n)
    cases rel with
    | ok live => exact ⟨⟨_,live⟩,hq⟩
  let t : (n : Nat) → {x : World β // State R (c n) x} := fun n =>
    Nat.rec ⟨s,related⟩ (fun n x => Classical.choose (next n x)) n
  exact ⟨fun n => (t n).1,rfl,fun n => Classical.choose_spec (next n (t n)),fun n => (t n).2⟩

theorem steps_total {one : Step α} (total : ∀ w, ∃ o, one w o) (n : Nat) (w : World α) :
    ∃ os, Steps one n w os := by
  induction n generalizing w with
  | zero => exact ⟨[],.nil w⟩
  | succ n ih =>
    obtain ⟨o,ho⟩ := total w
    cases o with
    | ok next a b => obtain ⟨os,hs⟩ := ih next; exact ⟨_,.more ho hs⟩
    | thrown | stop | outside => exact ⟨_,.last ho (by intro _ _ _ h; cases h)⟩

/-- For a functional step the relation contains the recorded list only. -/
theorem steps_record (one : TopControl.Relation.Step α) (n : Nat) (w : World α)
    (os : List (Outcome α)) : Steps (fun w o => o = one w) n w os ↔ os = record one n w := by
  constructor
  · intro run
    induction run with
    | nil => rfl
    | more head _ ih => rw [record,← head,ih]
    | @last n w o head ends =>
      rw [record,← head]
      cases o with
      | ok next a b => exact absurd rfl (ends next a b)
      | thrown | stop | outside => rfl
  · rintro rfl
    induction n generalizing w with
    | zero => exact .nil w
    | succ n ih =>
      rw [record]
      cases h : one w with
      | ok next a b => exact .more h.symm (ih next)
      | thrown | stop | outside => exact .last h.symm (by intro _ _ _ h; cases h)

#print axioms eval_graph
#print axioms run_graph
#print axioms eval_total
#print axioms run_total
#print axioms eval_expose
#print axioms run_expose
#print axioms patched_unrestricted
#print axioms evaluate
#print axioms programs
#print axioms history
#print axioms forever
#print axioms steps_total
#print axioms steps_record
end NiuePay.TopControl.Behaviors
