import DataRankedArray

/-! Discharge a prefix in declaration order. Each row can use the
    earlier answers and the induction hypothesis supplies the rest
    of the table. Skipped equations retain their original answers. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Sequential
open Schema Countdown
open FiniteChain (Args)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def held (pending : Nat → Bool) (n i : Nat) := Prefix.fixed n i || pending i

@[reducible] def replaceRow (b : Meaning) (n : Nat) (v : Args → Image) : Meaning :=
  ⟨fun i => if i = n then v else @Meaning.value b i,
    fun i => if i = n then fun xs => (v xs).yes else @Meaning.truth b i⟩

variable {p : Program} {pending : Nat → Bool} {n : Nat} {f : SpecFn}

theorem step (after : Supply.Solvable p (held pending (n+1))) (hit : p.specFns[n]? = some f)
    (solve : pending n = true ∨ Admits p n f) :
    Supply.Solvable p (held pending n) := by
  cases skip : pending n with
  | true =>
    have eq : held pending (n+1) = held pending n := by
      funext i
      by_cases same : i = n
      · simp [held,same,skip]
      · have lt : i < n+1 ↔ i < n := by omega
        simp [held,Prefix.fixed,lt]
    exact eq ▸ after
  | false =>
    have solve := solve.resolve_left (by simp [skip])
    intro b
    obtain ⟨v,works⟩ := solve b
    obtain ⟨M,sat,agree⟩ := after (replaceRow b n v)
    have len := (List.getElem?_eq_some_iff.mp hit).choose
    have earlier : Same M b (Prefix.fixed n) := by
      intro i yes
      have lt : i < n := of_decide_eq_true yes
      have known : Residual.declared p i = true := decide_eq_true (Nat.lt_trans lt len)
      obtain ⟨x,y⟩ := agree i (by simp [held,Prefix.fixed,known,show i < n+1 by omega])
      exact ⟨x.trans (if_neg (Nat.ne_of_lt lt)),y.trans (if_neg (Nat.ne_of_lt lt))⟩
    refine ⟨M,?_,?_⟩
    · intro i g xs atFn take
      by_cases same : i = n
      · subst i
        rw [hit] at atFn
        cases atFn
        have known : Residual.declared p n = true := decide_eq_true len
        obtain ⟨x,y⟩ := agree n (by simp [held,known,Prefix.fixed])
        have val : @Meaning.value M n = v := x.trans (if_pos rfl)
        have truth : @Meaning.truth M n = fun ys => (v ys).yes := y.trans (if_pos rfl)
        simp only [val,truth,works M earlier val xs,iff_self,and_self]
      · have lt : i < n+1 ↔ i < n := by omega
        exact sat i g xs atFn (by simpa [Extend.rest,held,Prefix.fixed,lt] using take)
    · intro i take
      have diff : i ≠ n := by
        intro eq
        subst i
        simp [held,Prefix.fixed,skip] at take
      have lt : i < n+1 ↔ i < n := by omega
      obtain ⟨x,y⟩ := agree i (by simpa [held,Prefix.fixed,lt] using take)
      exact ⟨x.trans (if_neg diff),y.trans (if_neg diff)⟩

abbrev Check := Program → Nat → SpecFn → Bool
def Sound (test : Check) : Prop :=
  ∀ {p i f}, test p i f = true → Admits p i f

def ready (test : Check) (p : Program) (pending : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => ready test p pending n &&
      p.specFns[n]?.any (fun f => pending n || test p n f)

variable {test : Check}

theorem fill (sound : Sound test) (ok : ready test p pending n = true)
    (after : Supply.Solvable p (held pending n)) : Supply.Solvable p pending := by
  induction n with
  | zero =>
    have eq : held pending 0 = pending := by funext i; simp [held,Prefix.fixed]
    exact eq ▸ after
  | succ n ih =>
    obtain ⟨rest,yes⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨g,hit,take⟩ := (Option.any_eq_true ..).mp yes
    exact ih rest (step after hit ((Bool.or_eq_true_iff.mp take).imp_right sound))

def accepts : Check := fun _ i f => says (Prefix.fixed i) f.body || read i f

theorem sound : Sound accepts := by
  intro p i f ok
  rcases Bool.or_eq_true_iff.mp ok with simple | write
  · intro b
    refine ⟨fun xs => @mean b p (.given f xs) f.body,?_⟩
    intro M same _ xs
    exact (same.mean _ _ simple).symm
  · exact Countdown.admits write

#print axioms step
#print axioms fill
#print axioms sound
end Makoto.S1.Raw.Full.Goal.Ranked.Sequential
