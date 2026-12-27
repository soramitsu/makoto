import EchoFixedSlots

/-! The handle invariant on the machine's actual remaining Core windows.
    Nested blocks and loop delimiters run before cleanup starts. -/
namespace Makoto.S1.HostLive.FixedSlots
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

def LoopOK (p : Schema.Program) (f : Func) (l : Raw.Loop) : Prop :=
  region p f l.head = true ∧ away f (operand l.cond) = true ∧ region p f l.body = true

inductive Scope (p : Schema.Program) (f : Func) : List Nat → Spine Window → Prop
  | bottom {live w} (ok : closes p f live (machine.rest w) = true) :
    Scope p f live [.block w]
  | block {w k} (ok : region p f (machine.rest w) = true) (tail : Scope p f (roots f) k) :
    Scope p f (roots f) (.block w::k)
  | loop {l phase first k} (ok : LoopOK p f l) (tail : Scope p f (roots f) k) :
    Scope p f (roots f) (.loop l phase first::k)

variable {p : Schema.Program} {f : Func} {w next : Window} {stmt : Stmt} {live : List Nat}
  {k tail : Spine Window} {l : Raw.Loop} {q : Phase} {first : Bool} {advice : Advice}
  {n : Nat} {sp : Span} {idx : Nat}

theorem checked (ok : check p f = true) :
    ∃ body, f.body = some body ∧ Scope p f (roots f) [Cont.block (machine.start body)] := by
  simp only [check,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨_,body,code,pass⟩ := ok
  exact ⟨body,code,.bottom (by rw [machine.init]; exact pass)⟩

theorem heads (ok : Scope p f live (.block w::k)) (end' : machine.fetch w = none) :
    Scope p f live k := by
  have eq := machine.current w
  rw [end',Option.map_none] at eq
  cases ok with
  | bottom pass =>
    cases h : machine.rest w with
    | nil => rw [h] at pass; contradiction
    | cons => rw [h] at eq; contradiction
  | block _ tail => exact tail

def At (p : Schema.Program) (f : Func) (live : List Nat) (stmt : Stmt)
    (next : Window) (k : Spine Window) : Prop :=
  (stable p f stmt.kind = true ∧ live = roots f ∧ Scope p f live (.block next::k)) ∨
  (∃ i, stmt.kind = .Drop ⟨i,[]⟩ ∧ dropping f stmt.kind = some i ∧
      i ∈ live ∧ Scope p f (erase live i) (.block next::k)) ∨
  (∃ o, stmt.kind = .Return o ∧ live = [] ∧ away f (o.toList.flatMap operand) = true)

theorem atSite (ok : Scope p f live (.block w::k))
    (found : machine.fetch w = some (stmt,next)) : At p f live stmt next k := by
  obtain ⟨kind,site,span⟩ := stmt
  have eq := machine.current w
  rw [found,Option.map_some] at eq
  have head : machine.rest w = ⟨kind,site,span⟩ :: machine.rest next := by
    cases h : machine.rest w <;> simp [h,uncons] at eq
    rw [eq.1,eq.2]
  cases ok with
  | bottom pass =>
    rw [head,closes] at pass
    cases spent : dropping f kind with
    | some i =>
      have cleaned := spent
      unfold dropping at cleaned
      split at cleaned <;> try contradiction
      split at cleaned <;> try contradiction
      cases cleaned
      simp only [spent,Bool.and_eq_true,List.contains_iff_mem] at pass
      exact .inr (.inl ⟨i,rfl,spent,pass.1,.bottom pass.2⟩)
    | none =>
      simp only [spent] at pass
      split at pass
      · simp only [Bool.and_eq_true,List.isEmpty_iff] at pass
        exact .inr (.inr ⟨_,rfl,pass.1.1,pass.2⟩)
      · simp only [Bool.and_eq_true,decide_eq_true_eq] at pass
        exact .inl ⟨pass.1.2,pass.1.1,.bottom pass.2⟩
  | block pass rest =>
    rw [head,region,Bool.and_eq_true] at pass
    exact .inl ⟨pass.1,rfl,.block pass.2 rest⟩

theorem unwound {d : Nat} {leave : Bool} (ok : Scope p f live k)
    (jump : Raw.unwind leave d k = .ok tail) : Scope p f live tail := by
  induction ok generalizing d with
  | bottom => cases d <;> simp [Raw.unwind] at jump
  | block _ _ ih => exact ih jump
  | @loop l phase first k loop rest ih =>
    cases d with
    | succ n => exact ih jump
    | zero =>
      cases phase <;> cases leave <;> simp [Raw.unwind] at jump <;> subst tail
      all_goals first | exact rest | exact .loop loop rest

/-- The destinations supplied by Raw.plan for a non-consuming step. -/
def allowed (p : Schema.Program) (f : Func) : Raw.Op → Prop
  | .enter code => region p f code = true
  | .loop l => LoopOK p f l
  | .ret => False
  | _ => True

private theorem callAllowed (i : Nat) (lock : Bool) :
    allowed p f (Raw.invoke p advice i lock) := by
  unfold Raw.invoke
  split <;> try trivial
  split <;> try trivial
  split <;> try trivial
  split <;> trivial

theorem planned {kind : StmtKind} (ok : stable p f kind = true) :
    allowed p f (Raw.plan p advice ⟨kind,n,sp⟩) := by
  rw [stable.eq_def] at ok
  simp only [Bool.and_eq_true] at ok
  have readable := ok.1.2
  cases kind
  case If =>
    simp only [Raw.plan]
    split <;> try trivial
    split
    · exact (Bool.and_eq_true_iff.mp ok.2).1
    · exact (Bool.and_eq_true_iff.mp ok.2).2
  case While =>
    obtain ⟨head,body⟩ := Bool.and_eq_true_iff.mp ok.2
    exact ⟨head,readable,body⟩
  case Call _ callee _ _ => cases callee; exact callAllowed _ _
  case WithLock => exact callAllowed _ _
  case Switch | Return | Spawn | Unreachable | Ghost => contradiction
  all_goals simp only [Raw.plan,atom] <;> repeat' first | trivial | split

#print axioms atSite
#print axioms unwound
#print axioms planned
end Makoto.S1.HostLive.FixedSlots
