import WindowsScheduleUniform
import WindowsScheduleRefused
import WindowsScheduleCopy

/-! Check one caller contract on both launch outcomes. For a grant,
    every reachable order must deliver the checked worker value and
    end with the same caller result. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
variable {bs : List UInt8} {depth entry : Nat} {p : Schema.Program} {b : Raw.Budget}
    {args : List Raw.Full.Value} {input : Calls.Oracle} {sizes : Sizes} {result : JoinResults}
    {c : Codes Raw.Full.Value} {fuel : Nat}

variable {deniedFuel : Nat} {no : Declined.Receipt Raw.Window} {leaves : List ExitLeaf}

def verifyAll (bs : List UInt8) (depth : Nat) (b : Raw.Budget)
    (args : List Raw.Full.Value) (input : Calls.Oracle) (sizes : Sizes)
    (c : Codes Raw.Full.Value) (fuel deniedFuel : Nat) :
    Option (Schema.Program × Nat × JoinResults × Declined.Receipt Raw.Window × List ExitLeaf) := do
  let (p,i,r,no) ← verifyRecovery bs depth b args input sizes deniedFuel
  let leaves ← Explore.verify bs depth b c fuel (tapes r)
  guard (leaves.all (exactExit r))
  return (p,i,r,no,leaves)

theorem allChecked [Goal.Meaning]
    (ok : verifyAll bs depth b args input sizes c fuel deniedFuel =
      some (p,entry,result,no,leaves)) :
    verifyRecovery bs depth b args input sizes deniedFuel = some (p,entry,result,no) ∧
    verifySchedules bs depth b args input sizes c fuel = some (p,entry,result,leaves) := by
  simp only [verifyAll,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨p,i,r,no,checked,leaves,tree,_,all,rfl,rfl,rfl,rfl,rfl⟩ := ok
  have hit := (yieldRecovery checked).1
  exact ⟨checked,by simp [verifySchedules,hit,tree,-List.all_eq_true,all,guard]⟩

theorem windowsScheduled [Goal.Meaning]
    (ok : verifyAll bs depth b args input sizes c fuel deniedFuel =
      some (p,entry,result,no,leaves)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some entry ∧
    p.fns[entry]? = some no.caller ∧ no.caller.ensures ≠ [] ∧
    Goal.Promises p no.caller args result.parent.memory.live.store result.parent.value ∧
    Goal.Promises p no.caller args no.out.memory.live.store no.out.value ∧
    Explore.Covers p entry b c fuel (tapes result) leaves ∧
    ∀ seed, Completed Raw.machine p entry b c fuel result seed ∧
      Completed Raw.source p entry b c fuel result seed ∧ Recovery p entry b seed c [] 0 no := by
  obtain ⟨deny,grant⟩ := allChecked ok
  obtain ⟨_,fn,bad,replay⟩ := yieldRecovery deny
  obtain ⟨_,rep,root,⟨f,called,has,good⟩,cover,all⟩ := scheduled grant
  cases Option.some.inj (called.symm.trans fn)
  exact ⟨rep,root,fn,has,good,bad,cover,fun seed =>
    ⟨(bothOrders cover all seed).1,(bothOrders cover all seed).2,replay seed c⟩⟩

#print axioms allChecked
#print axioms windowsScheduled
end Makoto.S1.Cooperative.Network.Typed.Fork
