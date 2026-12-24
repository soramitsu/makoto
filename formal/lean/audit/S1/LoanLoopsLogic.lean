import LoanRecognizeRefuse

/-! Strengthen the typed calculus at loop heads and exits. The invariant
and rank must be observable in the actual frame at the loop boundary. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
open Control Steps Contracts
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

def expected (slot site : Nat) : LoopSpec :=
  ⟨site,conservation,.localVar (if slot = 4 then 2 else 0)⟩

def Seen (j k : Nat) (s : Frame) := Contracts.At (expected j 0) s k

def back : Exit Value → Bool
  | .normal | .jump false 0 => true
  | _ => false

def branches (j : Nat) (e : Exit Value) : Prop :=
  if j = 4 then back e = true else e = .jump true 0 ∨ e = .jump false 1

def leave (j k : Nat) (q : Goal) (inv : Nat → Frame → Prop) : Goal :=
  fun e t => ((back e = false → Seen j k t) ∧
    (back e = true → Seen j (k-1) t) ∧ branches j e) ∧
    again q (fun v => ∃ m, m < k ∧ inv m v) e t

def condition (l : Layout) : Code → Goal → Frame → Prop
  | .skip,q,s => q .normal s
  | .run ops,q,s => actions l ops (q .normal) s
  | .jump b d,q,s => q (.jump b d) s
  | .stop none,q,s => l.result = .Unit ∧ q (.ret none) s
  | .stop (some j),q,s =>
    ∃ a, s j = some (.scalar a) ∧ l.slots[j]? = some l.result ∧ Fits l.result a ∧
      q (.ret (some (.scalar a))) s
  | .seq a b,q,s => condition l a (chain q (condition l b q)) s
  | .branch j a b,q,s =>
    ∃ c, flag l j s c ∧ if c then condition l a q s else condition l b q s
  | .loop h j a,q,s =>
    ∃ inv : Nat → Frame → Prop, (∃ k, inv k s) ∧ (∀ k u, inv k u → Seen j k u) ∧
      ∀ k u, inv k u → actions l h (fun t => ∃ c, flag l j t c ∧ Seen j k t ∧
        if c then condition l a (leave j k q inv) t else j = 4 ∧ k = 0 ∧ q .normal t) u

variable {p : Schema.Program} {l : Layout} {q q' : Goal} {s : Frame} {code : Code}

theorem live (link : Interface p) {ops : List Loop.Op} {r : Frame → Prop}
    (ok : actions l ops r s) (o : Choice) :
    ∃ t, (machine p).run o ops s = some t ∧ r t := by
  obtain ⟨t,h,done,_⟩ := straight linked ok o
  exact ⟨t,by rw [interface_model link]; exact h,done⟩

theorem test_eq {j : Nat} {b : Bool} (h : flag l j s b) :
    (machine p).test j s = some b := by simp [machine,model,h.2]

theorem operational (link : Interface p) (ok : condition l code q s)
    (finish : ∀ e t, q e t → q' e t) : pre (machine p) code q' s := by
  induction code generalizing q q' s with
  | skip => exact finish _ _ ok
  | run ops =>
    intro c
    obtain ⟨t,exec,last⟩ := live (ops := ops) (l := l) (r := q .normal) link ok c
    exact ⟨t,exec,finish _ _ last⟩
  | jump b d => exact finish _ _ ok
  | stop j =>
    cases j with
    | none => exact finish _ _ ok.2
    | some j =>
      obtain ⟨a,read,_,_,last⟩ := ok
      exact ⟨.scalar a,read,finish _ _ last⟩
  | seq a b first rest =>
    refine first (q := chain q (condition l b q)) (q' := chain q' (pre (machine p) b q')) ok ?_
    intro e t done
    cases e with
    | normal => exact rest (q := q) done finish
    | ret _ | jump _ _ => exact finish _ _ done
  | branch j a b left right =>
    obtain ⟨c,test,next⟩ := ok
    refine ⟨c,test_eq test,?_⟩
    cases c
    · exact right (q := q) (by simpa using next) finish
    · exact left (q := q) (by simpa using next) finish
  | loop h j a body =>
    obtain ⟨inv,init,_,step⟩ := ok
    refine ⟨inv,init,?_⟩
    intro n u valid c
    obtain ⟨t,exec,b,test,_,after⟩ := live link (step n u valid) c
    refine ⟨t,b,exec,test_eq test,?_⟩
    cases b with
    | false => exact finish _ _ after.2.2
    | true =>
      simp only [if_true] at after ⊢
      apply body after
      intro e v post
      have h := post.2
      cases e with
      | normal => exact h
      | ret _ => exact finish _ _ h
      | jump b d =>
        cases d with
        | succ d => exact finish _ _ h
        | zero =>
          cases b with
          | true => exact finish _ _ h
          | false => exact h

#print axioms live
#print axioms operational
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
