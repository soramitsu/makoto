import WeightedSyntax

/-! Remember strict comparisons along the path to each read. The
key includes the complete index expression. Comparisons such as a < b
and b > a share a key. Equal values cannot satisfy a strict test. -/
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

def Guard.check (ns : List Nat) (m hi : Nat) :
    Guard → History → (Bool → History → Bool) → Bool
  | .cmp l r gt, h, f => decide (l.Fits ns m hi ∧ r.Fits ns m hi) &&
    (if gt then pair h r l f else pair h l r f)
  | .neg p, h, f => p.check ns m hi h (fun v t => f (!v) t)
  | .join e p q, h, f =>
    p.check ns m hi h (fun v t => if v = e then f e t else q.check ns m hi t f)

theorem Guard.checked (prev : h.TrueAt k u a) (bound : k ≤ m) (le : u ≤ hi)
    (pass : g.check ns m hi h next = true) :
    g.Safe ns k u a ∧ ∃ t : History, t.TrueAt k u a ∧ next (g.eval k u a) t = true := by
  induction g generalizing h next with
  | cmp l r gt =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at pass
    have inside (x : Load) (v : x.Fits ns m hi) : x.Fits ns k u := by
      cases i : x.index.inner <;>
        simp [Load.Fits,Grid.Index.atPoint,Grid.Index.base,i] at v ⊢ <;> omega
    refine ⟨⟨inside l pass.1.1,inside r pass.1.2⟩,?_⟩
    cases gt <;> exact pair_ok prev pass.2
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
