import ThreadQuestionFacts
import HostQuestionRangeState
import HostSpawn

/-! The logical result of spawn is Option Unit. The concrete identifier
    remains in the scheduler slot and in the separate worker right. Both
    branches consume the moved operands. The transport lemma starts from
    correspondence with the residual frame, after operand evaluation. -/
namespace Makoto.S1.Raw.Full.ThreadQuestions.SpawnPost
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 3000000

def eraseAnswer : S1.Value → Option Image
  | .optional none => some (.node .none [])
  | .optional (some (.task _)) => some (.node .some [.unit])
  | _ => none

def value : Option Tasks.TaskId → Image
  | none => .node .none []
  | some _ => .node .some [.unit]

def variableAt (n : Nat) := Term.var (.free n (.Option .Unit))

def valuation (ρ : Valuation) (n : Nat) (j : Option Tasks.TaskId) :=
  ρ.with (.free n (.Option .Unit)) (value j)

def aligns [Meaning] (p : Schema.Program) (R : S1.Value → Image → Prop) (ρ : Valuation) :
    Option S1.Value → Option Term → Prop
  | none,none => True
  | some a,some t => R a (t.val p ρ)
  | _,_ => False

theorem erased (j : Option Tasks.TaskId) : eraseAnswer (HostSpawn.answer j) = some (value j) := by
  cases j <;> rfl

theorem fits (p : Schema.Program) (strict : Bool) (j : Option Tasks.TaskId) :
    Fit p strict (carrier p (.Option (.Task .Unit))) (value j) := by
  cases j
  · exact .none
  · exact .some .unit

theorem unchanged [Meaning] (ρ : Valuation) (n : Nat) (j : Option Tasks.TaskId) :
    Agree n ρ (valuation ρ n j) := Agree.refl.fresh (Nat.le_refl _)

theorem widthMoved (σ : Sym) (args : List Schema.Operand) :
    (σ.moved args).cur.length = σ.cur.length := by
  induction args generalizing σ with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [Sym.moved,ih]

variable {p : Schema.Program} {f : Func} {n d child : Nat} {vers : List Nat}
  {args : List Schema.Operand} {σ τ : Sym} {ρ : Valuation} {out : Out} {j : Option Tasks.TaskId}

def after (n d k : Nat) (σ : Sym) (args : List Schema.Operand) : Sym :=
  ⟨σ.binders ++ [⟨n,.Option .Unit,.version d k⟩],σ.facts,
    (σ.moved args).cur.set d (some (variableAt n))⟩

/-- The Unit payload has no additional range or refinement obligation. -/
theorem wfResult (p : Schema.Program) (n : Nat) :
    wf p (.Option .Unit) (variableAt n) = some [] := by rfl

theorem shape (ok : spawn p f n vers σ d child args = some out) :
    ∃ dst k, f.locals[d]? = some dst ∧ dst.ty = .Option (.Task .Unit) ∧
      vers[d]? = some k ∧ out = ⟨some (after n d k σ args),[],[],1,vers.set d (k+1)⟩ := by
  simp only [spawn,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Static.guarded] at ok
  obtain ⟨_,_,dst,found,_,ty,k,version,ws,known,rfl⟩ := ok
  have eq := Option.some.inj (known.symm.trans (wfResult p n))
  subst ws
  exact ⟨dst,k,found,ty,version,by simp [after,variableAt,Var.name]⟩

theorem afterLow [Meaning] (old : σ.low n = true) (d k : Nat) (args : List Schema.Operand) :
    (after n d k σ args).low (n+1) = true := by
  have cur := (Bool.and_eq_true_iff.mp (movedLow (os := args) old)).2
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
  · exact fun x h => HostQuestions.lowNext (List.all_eq_true.mp (Bool.and_eq_true_iff.mp old).1 x h)
  · rintro (_ | x) inside
    · rfl
    rcases List.mem_or_eq_of_mem_set inside with mem | eq
    · exact HostQuestions.lowNext (List.all_eq_true.mp cur (some x) mem)
    · cases eq
      simp [variableAt,Term.low]

variable [Meaning]

theorem assigned (p : Schema.Program) (ρ : Valuation) (n : Nat) (j : Option Tasks.TaskId) :
    (variableAt n).val p (valuation ρ n j) = value j := by
  simp [variableAt,valuation]

theorem wfFacts {ws : List Term} (known : wf p (.Option .Unit) (variableAt n) = some ws)
    (ρ : Valuation) (j : Option Tasks.TaskId) :
    ∀ a ∈ ws, a.holds p (valuation ρ n j) := by
  apply wfHolds known rfl
  rw [assigned]
  exact fits p true j

structure Result (p : Schema.Program) (n d : Nat) (vers : List Nat)
    (σ : Sym) (args : List Schema.Operand) (ρ : Valuation) (j : Option Tasks.TaskId)
    (out : Out) (τ : Sym) : Prop where
  next : out.next = some τ
  version : ∃ k, vers[d]? = some k ∧ out.vers = vers.set d (k+1) ∧
    τ.binders = σ.binders ++ [⟨n,.Option .Unit,.version d k⟩]
  used : out.used = 1
  exits : out.exits = []
  goals : out.goals = []
  agree : Agree n ρ (valuation ρ n j)
  typed : Typed p (valuation ρ n j)
  low : τ.low (n+1) = true
  facts : ∀ a ∈ τ.facts, a.holds p (valuation ρ n j)
  width : τ.cur.length = σ.cur.length
  dest : τ.at d = some (variableAt n)
  write : eraseAnswer (HostSpawn.answer j) = some ((variableAt n).val p (valuation ρ n j))
  other : ∀ i, i ≠ d → τ.at i = (σ.moved args).at i

theorem realized (ok : spawn p f n vers σ d child args = some out)
    (old : σ.low n = true) (width : σ.cur.length = f.locals.length)
    (fine : Typed p ρ) (facts : ∀ a ∈ σ.facts, a.holds p ρ) (j : Option Tasks.TaskId) :
    ∃ τ, Result p n d vers σ args ρ j out τ := by
  obtain ⟨dst,k,decl,_,atD,rfl⟩ := shape ok
  have lt : d < (σ.moved args).cur.length := by
    rw [widthMoved,width]
    exact (List.getElem?_eq_some_iff.mp decl).choose
  refine ⟨after n d k σ args,rfl,⟨k,atD,rfl,rfl⟩,rfl,rfl,rfl,unchanged ρ n j,
    fine.with (fits p false j),afterLow old _ _ _,factsMove (σ := σ) old (unchanged ρ n j) facts,
    ?_,?_,?_,?_⟩
  · simp [after,widthMoved]
  · simp [Sym.at,after,lt]
  · rw [assigned,erased]
  · intro i ne
    simp [Sym.at,after,Ne.symm ne]

theorem transport {a : HostSpawn.Request} {R : S1.Value → Image → Prop}
    (post : Result p n a.dst vers σ args ρ j out τ)
    (old : σ.low n = true)
    (residual : ∀ i, aligns p R ρ (a.residual i) ((σ.moved args).at i))
    (answer : R (HostSpawn.answer j) (value j)) (q : HostSpawn.Snapshot) :
    ∀ i, aligns p R (valuation ρ n j) ((HostSpawn.reply q a j).slots i) (τ.at i) := by
  intro i
  have written := HostSpawn.returned q a j
  by_cases same : i = a.dst
  · subst i
    rw [post.dest,written.1]
    change R _ _
    rw [assigned]
    exact answer
  rw [post.other i same,written.2.1 i same]
  have before := residual i
  cases slot : (σ.moved args).at i with
  | none =>
    rw [slot] at before
    cases got : a.residual i <;> rw [got] at before <;> exact before
  | some t =>
    rw [slot] at before
    have keep := Term.sameVal (p := p) (Sym.lowAt old (movedLess slot)) post.agree
    cases got : a.residual i <;> rw [got] at before
    · exact before
    · simp only [aligns,keep] at before ⊢
      exact before

#print axioms realized
#print axioms transport
end Makoto.S1.Raw.Full.ThreadQuestions.SpawnPost
