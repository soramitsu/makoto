import WeightedSyntax

/-! Remember strict comparisons along the path to each read. The
key includes the complete index expression. Comparisons such as a < b
and b > a share a key. Non-strict tests negate a strict comparison.
Equality rules out both strict orders, so a later comparison with the
same operands can reuse either fact, even in reverse order. -/
namespace Makoto.S1.Weighted
open Nest (Load)
open Forest (Roots)

abbrev History := List (Load × Load × Bool)

def History.TrueAt (h : History) (k u : Nat) (a : Roots) :=
  ∀ l r b, (l,r,b) ∈ h → decide (l.value k u a < r.value k u a) = b

def History.permits (h : History) (l r : Load) (b : Bool) :=
  decide ((l,r,!b) ∉ h) && (!b || (decide (l ≠ r) && decide ((r,l,true) ∉ h)))

variable {k u m hi : Nat} {a : Roots} {ns : List Nat} {h : History}
  {l r : Load} {b : Bool} {g : Guard} {next : Bool → History → Bool}

theorem History.extend (prev : h.TrueAt k u a)
    (test : decide (l.value k u a < r.value k u a) = b) :
    h.permits l r b = true ∧ History.TrueAt ((l,r,b)::h) k u a := by
  constructor
  · have consistent : (l,r,!b) ∉ h := by
      intro mem
      have ne := prev _ _ _ mem
      rw [test] at ne
      cases b <;> contradiction
    rw [permits,decide_eq_true consistent,Bool.true_and]
    cases b
    · rfl
    have lt := of_decide_eq_true test
    have diff : l ≠ r := by intro e; subst l; omega
    have reverse : (r,l,true) ∉ h := by
      intro mem
      have := of_decide_eq_true (prev _ _ _ mem)
      omega
    simp [diff,reverse]
  intro x y z mem
  rcases List.mem_cons.mp mem with eq | old
  · cases eq
    exact test
  exact prev _ _ _ old

def pair (h : History) (l r : Load) (next : Bool → History → Bool) :=
  (!h.permits l r true || next true ((l,r,true)::h)) &&
  (!h.permits l r false || next false ((l,r,false)::h))

theorem pair_ok (prev : h.TrueAt k u a) (pass : pair h l r next = true) :
    let b := decide (l.value k u a < r.value k u a)
    ∃ t : History, t.TrueAt k u a ∧ next b t = true := by
  generalize eq : decide (l.value k u a < r.value k u a) = v
  obtain ⟨ok,good⟩ := History.extend prev eq
  refine ⟨_,good,?_⟩
  rw [pair,Bool.and_eq_true] at pass
  cases v
  · simpa [ok] using pass.2
  simpa [ok] using pass.1

private def equalPair (h : History) (l r : Load) (f : Bool → History → Bool) :=
  pair h l r fun lt t => if lt then f false t else pair t r l fun gt => f (!gt)

private theorem equalPair_ok (prev : h.TrueAt k u a) (pass : equalPair h l r next = true) :
    ∃ t : History, t.TrueAt k u a ∧ next (decide (l.value k u a = r.value k u a)) t = true := by
  obtain ⟨t,ok,step⟩ := pair_ok prev pass
  split at step
  · rename_i lt
    have := of_decide_eq_true lt
    exact ⟨t,ok,by rwa [decide_eq_false (by omega)]⟩
  rename_i ge
  obtain ⟨v,good,done⟩ := pair_ok ok step
  refine ⟨v,good,?_⟩
  have : ¬ l.value k u a < r.value k u a := fun h => ge (decide_eq_true h)
  rw [← decide_not] at done
  rw [← show decide (l.value k u a = r.value k u a) =
    decide (¬r.value k u a < l.value k u a) by rw [decide_eq_decide]; omega] at done
  exact done

def Cmp.check (op : Cmp) (h : History) (l r : Load) (f : Bool → History → Bool) :=
  match op with
  | .lt => pair h l r f
  | .gt => pair h r l f
  | .le => pair h r l fun b => f (!b)
  | .ge => pair h l r fun b => f (!b)
  | .eq => equalPair h l r f
  | .ne => equalPair h l r fun b => f (!b)

theorem Cmp.checked {op : Cmp} (prev : h.TrueAt k u a) (pass : op.check h l r next = true) :
    ∃ t : History, t.TrueAt k u a ∧ next (op.value l r k u a) t = true := by
  cases op with
  | lt | gt => exact pair_ok prev pass
  | eq => exact equalPair_ok prev pass
  | le | ge =>
    rw [check] at pass
    simpa only [value,test,ge_iff_le,← decide_not,Int.not_lt] using pair_ok prev pass
  | ne =>
    rw [check] at pass
    simpa only [value,test,ne_eq,decide_not] using equalPair_ok prev pass

def Guard.check (ns : List Nat) (m hi : Nat) :
    Guard → History → (Bool → History → Bool) → Bool
  | .cmp l r op, h, f => decide (l.Fits ns m hi ∧ r.Fits ns m hi) && op.check h l r f
  | .neg p, h, f => p.check ns m hi h (fun v t => f (!v) t)
  | .join e p q, h, f =>
    p.check ns m hi h (fun v t => if v = e then f e t else q.check ns m hi t f)

theorem Guard.checked (prev : h.TrueAt k u a) (bound : k ≤ m) (le : u ≤ hi)
    (pass : g.check ns m hi h next = true) :
    g.Safe ns k u a ∧ ∃ t : History, t.TrueAt k u a ∧ next (g.eval k u a) t = true := by
  induction g generalizing h next with
  | cmp l r op =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at pass
    have inside (x : Load) (v : x.Fits ns m hi) : x.Fits ns k u := by
      cases i : x.index.inner <;>
        simp [Load.Fits,Grid.Index.atPoint,Grid.Index.base,i] at v ⊢ <;> omega
    refine ⟨⟨inside l pass.1.1,inside r pass.1.2⟩,?_⟩
    exact Cmp.checked prev pass.2
  | neg p ih =>
    rw [check] at pass
    exact ih prev pass
  | join e p q ih jt =>
    rw [check] at pass
    obtain ⟨safe,t,ok,step⟩ := ih prev pass
    rw [eval,Safe]
    split
    · rename_i eq
      rw [if_pos eq] at step
      exact ⟨⟨safe,fun ne => False.elim (ne eq)⟩,t,ok,step⟩
    rename_i ne
    rw [if_neg ne] at step
    obtain ⟨right,out⟩ := jt ok step
    exact ⟨⟨safe,fun _ => right⟩,out⟩

end Makoto.S1.Weighted
