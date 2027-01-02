import WindowsOracleUniversal

/-! Any actual prefix, even one stopped between a failed launch
    and a retry, extends to a return under every continuation of
    the allocation oracle. The remaining budget is the original
    budget less the exact number of answers already processed. -/
namespace Makoto.S1.Cooperative.Network.Draws
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {C V : Type}

variable [DecidableEq V] {cur : Raw.Cursor C} {p : Schema.Program}
    {b : Raw.Budget} {c : Codes V} {s : System C V} {data : Inputs V}
    {fuel : Nat} {leaves : List (Leaf C V)}
variable {alloc : Nat → Bool} {n : Nat} {z : Leaf C V}

inductive Prefix (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (c : Codes V) (alloc : Nat → Bool) :
    System C V → Inputs V → Nat → List (Answer V) → System C V → Inputs V → Nat → Prop where
  | nil (s : System C V) (data : Inputs V) (n : Nat) : Prefix cur p b c alloc s data n [] s data n
  | step {s : System C V} {data : Inputs V} {n : Nat} {d : Choice V} {xs u left k} : s.pool.stop = .live →
      pick cur p s data (alloc n) = some d →
      Prefix cur p b c alloc (tick cur p b c s d.answer) d.rest
        (n+d.bit.toList.length) xs u left k →
      Prefix cur p b c alloc s data n (d.answer::xs) u left k

variable {xs : List (Answer V)} {u : System C V} {left : Inputs V} {k : Nat}

theorem Prefix.cursor (part : Prefix cur p b c alloc s data n xs u left k) :
    run cur p b c s xs = u ∧ k = n + draws cur p b c s xs := by
  induction part with
  | nil => exact ⟨rfl,rfl⟩
  | @step s data n d xs u left k live selected rest ih =>
    refine ⟨ih.1,?_⟩
    rw [draws,← drawCount (picked selected).1,ih.2,Nat.add_assoc]
    cases d.bit <;> rfl

theorem Prefix.continues (part : Prefix cur p b c alloc s data n xs u left k)
    (ok : tree cur p b c fuel data (Explore.hide s) = some leaves) :
    xs.length ≤ fuel ∧ ∃ more,
      tree cur p b c (fuel-xs.length) left (Explore.hide u) = some more ∧
      ∀ other start, ∃ z, play cur p b c (fuel-xs.length) left u other start = some z ∧
        erase z ∈ more ∧ ∃ final ∈ leaves, final.state = Explore.hide z.state ∧
          final.rest = z.rest ∧ final.bits.drop (k-n) = z.bits ∧
          final.order.drop xs.length = z.order := by
  induction part generalizing fuel leaves with
  | nil =>
    refine ⟨Nat.zero_le _,leaves,ok,?_⟩
    intro other start
    obtain ⟨z,ran,member⟩ := coverage ok other start
    exact ⟨z,ran,member,erase z,member,rfl,rfl,by simp [erase],rfl⟩
  | @step s data n d xs u left k live selected rest ih =>
    cases fuel with
    | zero =>
      rw [tree,show (Explore.hide s).pool.stop = .live from live] at ok
      contradiction
    | succ fuel =>
      obtain ⟨decision,chosen,children,next,keep⟩ := descend live ok (alloc n)
      cases Option.some.inj (selected.symm.trans chosen)
      obtain ⟨bound,more,check,total⟩ := ih next
      simp only [List.length_cons,Nat.succ_sub_succ_eq_sub]
      refine ⟨Nat.succ_le_succ bound,more,check,?_⟩
      intro other start
      obtain ⟨z,played,mem,final,hit,stop,scripts,bits,order⟩ := total other start
      refine ⟨z,played,mem,_,keep final hit,stop,scripts,?_,order⟩
      have eq := rest.cursor.2
      have idx : k-n = d.bit.toList.length + (k-(n+d.bit.toList.length)) := by omega
      simp only [prepend,idx,← List.drop_drop,List.drop_left]
      exact bits

#print axioms Prefix.cursor
#print axioms Prefix.continues
end Makoto.S1.Cooperative.Network.Draws
