import Std

/- The interpreter keeps all data branches nondeterministic. Exception tests
   alone constrain the path. Each invocation starts with a fresh history of
   reset events, even though its scratch storage is physically static. -/
namespace NiuePay.SemanticsFlow
set_option autoImplicit false

structure Proc where
  rank : Nat
  cells : Nat
  risk : Bool
  cleanup : Bool
  decoder : Bool
  deriving Inhabited

inductive Op where
  | work | raise | catchFlag | reset (i : Nat) | use (i : Nat) | call (p : Proc)
  deriving Inhabited

structure View where
  ready : Nat
  pending : Bool
  deriving Inhabited

structure State where
  reset : Nat → Prop
  pending : Bool

def Covers (v : View) (s : State) :=
  (∀ i, v.ready.testBit i → s.reset i) ∧ (s.pending → v.pending)

def allowed (f : Proc) (v : View) : Op → Bool
  | .work => !v.pending
  | .raise => !v.pending && f.risk
  | .catchFlag => !f.decoder && !f.cleanup
  | .use i => !v.pending && i < f.cells && v.ready.testBit i
  | .reset i => !v.pending && i < f.cells
  | .call g =>
    (g.rank < f.rank || (g.rank == f.rank && f.cells == 0 && g.cells == 0)) &&
    (!g.risk || f.risk) && (!f.decoder || g.decoder) && (!v.pending || g.cleanup) &&
    (!f.cleanup || g.cleanup)

def advance (v : View) : Op → View
  | .reset i => ⟨v.ready ||| (2^i), v.pending⟩
  | .call g => ⟨v.ready, v.pending || g.risk⟩
  | .raise => ⟨v.ready,true⟩
  | .catchFlag => ⟨v.ready,false⟩
  | _ => v

/-- These conditions specify the required safety properties without masks. -/
def Legal (f : Proc) (s : State) : Op → Prop
  | .work => s.pending = false
  | .raise => s.pending = false ∧ f.risk
  | .catchFlag => f.decoder = false ∧ f.cleanup = false
  | .use i => s.pending = false ∧ i < f.cells ∧ s.reset i
  | .reset i => s.pending = false ∧ i < f.cells
  | .call g =>
    (g.rank < f.rank ∨ (g.rank = f.rank ∧ f.cells = 0 ∧ g.cells = 0)) ∧
    (g.risk → f.risk) ∧ (f.decoder → g.decoder) ∧ (s.pending → g.cleanup) ∧
    (f.cleanup → g.cleanup)

/-- Ordinary calls can return normally or set the flag. A cleanup
    entered with a pending exception preserves it. The caller retains
    its own history. No arithmetic or memory behavior is postulated. -/
inductive Effect (s : State) : Op → State → Prop where
  | work : Effect s .work s
  | use (i : Nat) : Effect s (.use i) s
  | reset (i : Nat) : Effect s (.reset i) ⟨fun j => i = j ∨ s.reset j,s.pending⟩
  | raise : Effect s .raise ⟨s.reset,true⟩
  | handle : Effect s .catchFlag ⟨s.reset,false⟩
  | call (g : Proc) (flag : Bool) (h : flag → g.risk) :
    Effect s (.call g) ⟨s.reset,s.pending || flag⟩

variable {s t : State} {v : View} {f g : Proc} {a : Op}

theorem legal (cov : Covers v s) (ok : allowed f v a) : Legal f s a := by
  have clear : v.pending = false → s.pending = false := by
    have h := cov.2
    cases hs : s.pending <;> simp [hs] at h ⊢ <;> exact h
  cases a <;> simp [allowed,Legal] at ok ⊢
  · exact clear ok
  · exact ⟨clear ok.1,ok.2⟩
  · exact ok
  · exact ⟨clear ok.1,ok.2⟩
  · exact ⟨clear ok.1.1,ok.1.2,cov.1 _ ok.2⟩
  · rcases ok with ⟨⟨⟨⟨r,e⟩,d⟩,p⟩,c⟩
    exact ⟨by simpa only [and_assoc] using r,fun h => e.resolve_left (by simp [h]),
      fun h => d.resolve_left (by simp [h]),
      fun h => p.resolve_left (by simp [cov.2 h]),
      fun h => c.resolve_left (by simp [h])⟩

theorem forward (cov : Covers v s) (step : Effect s a t) : Covers (advance v a) t := by
  cases step with
  | work | use => exact cov
  | raise => exact ⟨cov.1,fun _ => rfl⟩
  | handle => exact ⟨cov.1,id⟩
  | reset i =>
    refine ⟨fun j h => ?_,cov.2⟩
    simp only [advance,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    exact h.elim (fun h' => Or.inr (cov.1 _ h')) Or.inl
  | call g b h =>
    refine ⟨cov.1,?_⟩
    simpa only [advance,Bool.or_eq_true] using Or.imp cov.2 h

/-- A chain includes arbitrary recursion through scratch-free frames. -/
inductive Nested : Proc → Proc → Prop where
  | one {p q : Proc} {u : State} : Legal p u (.call q) → Nested p q
  | more {p q r : Proc} {u : State} : Nested p q → Legal q u (.call r) → Nested p r

theorem nesting (h : Nested f g) :
    (g.rank < f.rank ∨ g.rank = f.rank ∧ f.cells = 0 ∧ g.cells = 0) ∧
    (f.decoder → g.decoder) ∧ (g.risk → f.risk) := by
  induction h with
  | one e => exact ⟨e.1,e.2.2.1,e.2.1⟩
  | more _ e ih =>
    refine ⟨?_,fun h => e.2.2.1 (ih.2.1 h),fun h => ih.2.2 (e.2.1 h)⟩
    have h := ih.1
    have j := e.1
    omega

theorem noReentry (owns : f.cells ≠ 0) (calls : Nested f g) : g ≠ f := by
  rintro rfl
  have h := (nesting calls).1
  omega

#print axioms legal
#print axioms forward
#print axioms nesting
#print axioms noReentry
end NiuePay.SemanticsFlow
