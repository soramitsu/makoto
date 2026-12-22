import LoanControlEffects
import LoanControlSimulation

/-! Generate typed local proof obligations for an arbitrary successful
read of a Core block. No interpreter, schedule, or call result oracle
appears in the obligations. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured
open Control
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

abbrev Goal := Control.Post Frame Value

def flag (l : Layout) (j : Nat) (s : Frame) (b : Bool) :=
  l.slots[j]? = some .Bool ∧ s j = some (.scalar (.flag b))

def vc (l : Layout) : Code → Goal → Frame → Prop
  | .skip,q,s => q .normal s
  | .run ops,q,s => actions l ops (q .normal) s
  | .jump b d,q,s => q (.jump b d) s
  | .stop none,q,s => l.result = .Unit ∧ q (.ret none) s
  | .stop (some j),q,s =>
    ∃ a, s j = some (.scalar a) ∧ l.slots[j]? = some l.result ∧ Fits l.result a ∧
      q (.ret (some (.scalar a))) s
  | .seq a b,q,s => vc l a (chain q (vc l b q)) s
  | .branch j a b,q,s =>
    ∃ c, flag l j s c ∧ if c then vc l a q s else vc l b q s
  | .loop h j a,q,s =>
    ∃ inv : Nat → Frame → Prop, (∃ k, inv k s) ∧
      ∀ k u, inv k u → actions l h (fun t => ∃ c, flag l j t c ∧
        if c then vc l a (again q (fun v => ∃ r, r < k ∧ inv r v)) t else q .normal t) u

variable {p : Schema.Program} {l : Layout} {q q' : Goal} {s : Frame} {code : Code}

theorem discharge (link : Corresponds p prog) (ok : vc l code q s)
    (finish : ∀ e t, q e t → t 0 = s 0 → q' e t) : pre (model p) code q' s := by
  induction code generalizing q q' s with
  | skip => exact finish _ _ ok rfl
  | run ops =>
    intro c
    obtain ⟨t,exec,last,saved⟩ := straight (ops := ops) (l := l) (q := q .normal) link ok c
    exact ⟨t,exec,finish _ _ last saved⟩
  | jump b d => exact finish _ _ ok rfl
  | stop j =>
    cases j with
    | none => exact finish _ _ ok.2 rfl
    | some j =>
      obtain ⟨a,read,_,_,last⟩ := ok
      exact ⟨.scalar a,read,finish _ _ last rfl⟩
  | seq a b first rest =>
    refine first (q := chain q (vc l b q)) (q' := chain q' (pre (model p) b q')) ok ?_
    intro e t done saved
    cases e with
    | normal =>
      exact rest (q := q) done (fun e v post same => finish e v post (same.trans saved))
    | ret _ | jump _ _ => exact finish _ _ done saved
  | branch j a b left right =>
    obtain ⟨c,test,next⟩ := ok
    refine ⟨c,by simp [model,test.2],?_⟩
    cases c
    · exact right (q := q) (by simpa using next) finish
    · exact left (q := q) (by simpa using next) finish
  | loop h j a body =>
    obtain ⟨inv,⟨k,init⟩,step⟩ := ok
    refine ⟨fun k t => inv k t ∧ t 0 = s 0,⟨k,init,rfl⟩,?_⟩
    rintro n u ⟨live,saved⟩ c
    obtain ⟨t,exec,⟨b,test,after⟩,kept⟩ := straight link (step n u live) c
    refine ⟨t,b,exec,by simp [model,test.2],?_⟩
    cases b with
    | false =>
      simp only [Bool.false_eq_true,if_false] at after ⊢
      exact finish _ _ after (kept.trans saved)
    | true =>
      simp only [if_true] at after ⊢
      apply body after
      intro e v post same
      have retain := same.trans (kept.trans saved)
      cases e with
      | normal =>
        obtain ⟨r,lt,next⟩ := post
        exact ⟨r,lt,next,retain⟩
      | ret _ => exact finish _ _ post retain
      | jump b d =>
        cases d with
        | succ d => exact finish _ _ post retain
        | zero =>
          cases b with
          | true => exact finish _ _ post retain
          | false =>
            obtain ⟨r,lt,next⟩ := post
            exact ⟨r,lt,next,retain⟩

def Valid (p : Schema.Program) (id limit : Nat) (init : Frame → Prop)
    (result : Option Value → Frame → Prop) :=
  ∃ l code, layout p id = some l ∧ decode p id limit = some code ∧
    ∀ s, init s → vc l code (returns result) s

theorem safe {id limit : Nat} {init : Frame → Prop} {result : Option Value → Frame → Prop}
    (link : Corresponds p prog) (valid : Valid p id limit init result)
    (start : init s) (o : Nat → Choice) :
    ∃ code v t i, decode p id limit = some code ∧ result v t ∧ t 0 = s 0 ∧
      (∃ bound, ∀ f, bound ≤ f → run p id limit o s f = some ⟨.ret v,t,i⟩) ∧
      ∀ z, Control.Path (tick (model p) o) (.enter code [] s 0) z →
        Control.Path (tick (model p) o) z (.unwind ⟨.ret v,t,i⟩ []) ∧
        (z = .unwind ⟨.ret v,t,i⟩ [] ∨ ∃ y, tick (model p) o z = some y) := by
  obtain ⟨l,c,_,decoded,check⟩ := valid
  have ok := discharge (q' := returns (fun v t => result v t ∧ t 0 = s 0)) link (check s start)
    (by intro e t post same; cases e <;> first | exact False.elim post | exact ⟨post,same⟩)
  obtain ⟨v,t,i,⟨done,unchanged⟩,bound,runAll⟩ := total decoded ok o
  have exec := runAll bound (Nat.le_refl _)
  simp [run,decoded] at exec
  have path := simulation [] exec
  refine ⟨c,v,t,i,decoded,done,unchanged,⟨bound,runAll⟩,?_⟩
  intro z reached
  refine ⟨path.resume rfl reached,?_⟩
  rcases path.progress rfl reached with halted | ⟨y,next,_⟩
  · exact .inl halted
  · exact .inr ⟨y,next⟩

#print axioms discharge
#print axioms safe
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured
