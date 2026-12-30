import DataRankedRecordModel

/-! Complete a dependency prefix when each next declaration has a
    solution under the equations already established. Preserve the
    equations under arbitrary changes to all later declarations. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Ordered
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def Installed (p : Program) (n : Nat) :=
  ∃ b : Meaning, ∀ M, Same M b (Prefix.fixed n) → Extend.Holds p (Prefix.fixed n) M

def Sound (test : Sequential.Check) :=
  ∀ {p i f b}, test p i f = true →
    Extend.Holds p (Prefix.fixed i) b → Iteration.Works p i f b

variable {p : Program} {n : Nat} {test : Sequential.Check}

theorem step (ok : Sound test) (before : Installed p n)
    (next : p.specFns[n]?.any (test p n) = true) : Installed p (n+1) := by
  obtain ⟨g,atFn,can⟩ := (Option.any_eq_true ..).mp next
  obtain ⟨b,done⟩ := before
  obtain ⟨v,solve⟩ := ok can (done b (fun _ _ => ⟨rfl,rfl⟩))
  refine ⟨Sequential.replaceRow b n v,?_⟩
  intro M same
  have prior : Same M b (Prefix.fixed n) := by
    intro j selected
    have lt : j < n := of_decide_eq_true selected
    obtain ⟨x,y⟩ := same j (decide_eq_true (Nat.lt_succ_of_lt lt))
    exact ⟨x.trans (if_neg (Nat.ne_of_lt lt)),y.trans (if_neg (Nat.ne_of_lt lt))⟩
  intro i f xs hit chosen
  have inside : i < n+1 := of_decide_eq_true chosen
  by_cases eq : i = n
  · subst i
    rw [atFn] at hit
    cases hit
    obtain ⟨x,y⟩ := same n (decide_eq_true (Nat.lt_succ_self n))
    have val : @Meaning.value M n = v := x.trans (if_pos rfl)
    have truth : @Meaning.truth M n = fun ys => (v ys).yes := y.trans (if_pos rfl)
    simp only [val,truth,solve M prior val xs,iff_self,and_self]
  · exact done M prior i f xs hit (decide_eq_true (show i < n by omega))

def checked (test : Sequential.Check) (p : Program) : Nat → Bool
  | 0 => true
  | n+1 => checked test p n && p.specFns[n]?.any (test p n)

theorem install (sound : Sound test) (ok : checked test p n = true) : Installed p n := by
  induction n with
  | zero =>
    refine ⟨FiniteChain.empty,?_⟩
    intro _ _ _ _ _ _ never
    simp [Prefix.fixed] at never
  | succ n ih =>
    obtain ⟨before,after⟩ := Bool.and_eq_true_iff.mp ok
    exact step sound (ih before) after

def check (width n : Nat) (group later : Nat → Bool) (p : Program) (u : Plan) : Bool :=
  checked (Records.accepted width) p n && Positive.cut p n group later u

variable {width : Nat} {group later : Nat → Bool} {u : Plan}

theorem modeled (ok : check width n group later p u = true) : ∃ M, Follows p M := by
  obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨M,sat⟩ := install (test := Records.accepted width) (fun h s => Records.sound h s) first
  apply (Positive.possible rest).mpr
  have layout := rest
  simp only [Positive.cut,Bool.and_eq_true,beq_iff_eq] at layout
  exact ⟨M,(Prefix.equations layout.1.1.2).mpr (sat M (fun _ _ => ⟨rfl,rfl⟩))⟩

#print axioms step
#print axioms install
#print axioms modeled
end Makoto.S1.Raw.Full.Goal.Ranked.Ordered
