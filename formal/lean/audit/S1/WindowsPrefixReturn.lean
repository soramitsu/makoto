import WindowsPrefixYield
import WindowsPrefixDeclined

/-! The granted and refused paths both start at the original cursor.
    The longer prefix therefore suffices for both outcomes. Histories
    and unread suffixes may differ. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def count (p : Schema.Program) (entry : Nat) (b : Raw.Budget) (args : List Raw.Full.Value)
    (input : Calls.Oracle) (r : JoinResults) (no : Invocation.Denial) : Option Nat := do
  let yes ← grantedCount p entry b args input r
  return max yes (deniedReads p b no)

variable {p q : Schema.Program} {entry fid deniedFuel n : Nat} {b : Raw.Budget}
    {args : List Raw.Full.Value} {input : Calls.Oracle} {sizes : Sizes}
    {r : JoinResults} {no : Invocation.Denial}

theorem continuationsInput
    (ok : Invocation.continuations b args input deniedFuel (yieldAt p entry b args input sizes) =
      some (q,fid,r,no))
    (counted : count p entry b args input r no = some n)
    {i : Calls.Oracle} (same : Agree n input i) :
    ∃ (a c d : Calls.Oracle) (h j l : List Calls.State),
      Invocation.continuations b args i deniedFuel (yieldAt p entry b args i sizes) =
        some (q,fid,⟨replace r.worker a h,replace r.parent c j⟩,
          {no with
            before := {no.before with input := i}
            capture := Stdin.transferInput no.capture i
            out := replace no.out d l}) := by
  simp only [Invocation.continuations,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨q',j,g,result,ran,f,fn,cfg,init,store,prep,refusal,bad,prog,idx,rfl,rfl⟩ := ok
  simp only [count,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at counted
  obtain ⟨used,granted,rfl⟩ := counted
  obtain ⟨a,c,hw,hp,success⟩ := yieldAtInput ran granted (same.mono (Nat.le_max_left _ _))
  have bound : Agree (deniedReads q' b refusal) input i := by
    rw [← (Stdin.yieldAtSource ran).1]
    exact same.mono (Nat.le_max_right _ _)
  obtain ⟨d,l,failed⟩ := declinedInput bad bound
  refine ⟨a,c,d,hw,hp,l,?_⟩
  simp only [Invocation.continuations,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq]
  exact ⟨q',j,g,⟨replace result.worker a hw,replace result.parent c hp⟩,success,f,fn,cfg,init,
    store,prep,_,failed,prog,idx,rfl,rfl⟩

#print axioms continuationsInput
end Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
