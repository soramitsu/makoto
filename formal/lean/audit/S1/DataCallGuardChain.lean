import DataCallGuardPlan

/-! The lookahead has no fixed call count. Given a recognized tail,
    extending it with any sequence of preserving calls and local
    computations retains every call in order, including repeated sites. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000

def carries (p : Program) (i j : Nat) : StmtKind → Bool
  | .Call dst (.Fn k) xs _ => protects p i j dst k xs
  | .Let l value => decide (i ≠ l ∧ j ≠ l) && unchanged value
  | _ => false

def directCall (x : Stmt) : Bool :=
  match x.kind with
  | .Call _ (.Fn _) _ _ => true
  | _ => false

theorem chain {p : Program} {fid i j depth : Nat} {xs tail : Block}
    {last : Guarded p fid i j tail} (endAt : leading p fid i j depth tail = some last)
    (stable : ∀ x ∈ xs, carries p i j x.kind = true) :
    ∃ head, leading p fid i j depth (xs ++ tail) = some head ∧
      head.calls = xs.filter directCall ++ last.calls ∧ head.rest = last.rest := by
  induction xs with
  | nil => exact ⟨last,endAt,rfl,rfl⟩
  | cons x xs ih =>
    have now := stable x (.head _)
    obtain ⟨found,hit,calls,rest⟩ := ih fun y mem => stable y (List.mem_cons_of_mem _ mem)
    obtain ⟨kind,site,span⟩ := x
    change carries p i j kind = true at now
    unfold carries at now
    split at now
    · simp only [List.cons_append,leading,now,↓reduceDIte,hit,Option.some.injEq]
      refine ⟨_,rfl,?_,rest⟩
      simp [directCall,calls]
    · rename_i l value
      simp only [Bool.and_eq_true,decide_eq_true_eq] at now
      obtain ⟨⟨left,right⟩,read⟩ := now
      have keep : i ≠ l ∧ j ≠ l ∧ unchanged value = true := ⟨left,right,read⟩
      simp only [List.cons_append,leading,dif_pos keep,hit,
        Option.map_some,Option.some.injEq]
      refine ⟨_,rfl,?_,rest⟩
      simp [directCall,calls]
    contradiction

#print axioms chain
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
