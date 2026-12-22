import LoanLoopsStack

/-! Loop guard slots in preorder. Any loop found by executing a
prefix comes from this finite static list, including on restart. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
open Control Steps Contracts
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

def tags : Code → List Nat
  | .loop _ j b => j :: tags b
  | .seq a b | .branch _ a b => tags a ++ tags b
  | _ => []

def savedTags : Stack → List Nat
  | [] => []
  | .block b :: k => tags b ++ savedTags k
  | .restart h j b :: k => tags (.loop h j b) ++ savedTags k

def remaining : State → List Nat
  | .enter c k _ _ => tags c ++ savedTags k
  | .unwind _ k => savedTags k

variable {z w : State} {j : Nat}

theorem pop_tags {r : Done Frame Value} {k : Stack} {top : Cont (List Loop.Op)}
    (h : j ∈ remaining (pop r top k)) : j ∈ savedTags (top :: k) := by
  rcases r with ⟨e,t,i⟩
  cases top with
  | block b => cases e <;> simp_all [pop,remaining,savedTags]
  | restart a u b =>
    cases e with
    | normal => exact h
    | ret _ => exact List.mem_append_right _ h
    | jump b d =>
      cases b <;> cases d <;> first | exact h | exact List.mem_append_right _ h

variable {p : Schema.Program} {o : Nat → Choice}

theorem within (edge : tick (machine p) o z = some w)
    (found : j ∈ remaining w) : j ∈ remaining z := by
  cases z with
  | unwind r k =>
    cases k with
    | nil => contradiction
    | cons top k =>
      cases Option.some.inj edge
      exact pop_tags found
  | enter c k s i =>
    cases c with
    | skip | jump _ _ =>
      cases Option.some.inj edge
      exact List.mem_append_right _ found
    | stop slot =>
      cases slot with
      | none =>
        cases Option.some.inj edge
        exact List.mem_append_right _ found
      | some j =>
        simp only [tick,Option.map_eq_some_iff] at edge
        obtain ⟨_,_,rfl⟩ := edge
        exact List.mem_append_right _ found
    | run ops =>
      simp only [tick,Option.map_eq_some_iff] at edge
      obtain ⟨_,_,rfl⟩ := edge
      exact List.mem_append_right _ found
    | seq a b =>
      cases Option.some.inj edge
      simpa only [remaining,tags,savedTags,List.append_assoc] using found
    | branch u a b =>
      simp only [tick,Option.map_eq_some_iff] at edge
      obtain ⟨c,_,rfl⟩ := edge
      simp only [remaining,tags,List.mem_append] at found ⊢
      exact found.imp_left (by cases c; exact Or.inr; exact Or.inl)
    | loop h u a =>
      simp only [tick,bind,Option.bind_eq_some_iff] at edge
      obtain ⟨t,_,c,_,next⟩ := edge
      cases c <;> cases Option.some.inj next
      · exact List.mem_append_right _ found
      · simp only [remaining,tags,savedTags,List.mem_append,List.mem_cons] at found ⊢
        exact found.elim (fun ok => Or.inl (Or.inr ok)) id

theorem origin {code : Code} {s t : Frame} {i : Nat} {k : Stack}
    {h : List Loop.Op} {body : Code}
    (path : Control.Path (tick (machine p) o) (.enter code [] s 0) (.enter (.loop h j body) k t i)) :
    j ∈ tags code := by
  have carry {z w : State} (steps : Control.Path (tick (machine p) o) z w)
      (last : j ∈ remaining w) : j ∈ remaining z := by
    induction steps with
    | done => exact last
    | next edge _ ih => exact within edge (ih last)
  simpa [remaining,savedTags] using carry path (by simp [remaining,tags])

#print axioms origin
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
