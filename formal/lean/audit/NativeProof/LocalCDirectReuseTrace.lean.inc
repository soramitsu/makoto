import LocalCDirectReuseEvents
import LocalCReuseCounts

/-!
No event at registration is chosen by the replay script. Split both
whole executions at the reached row header and substitute the derived
list of effects up to and including the two calls in record_inputs.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Eval matchesFiles)
open LocalCEnter (Order)
open LocalCPrepare (Initial Valid Command count)
open LocalCAppend (Spare)
open LocalCTableInit (Zero)
open LocalCGuardLog (Difference)

variable {v : Visible} {m : Memory} {f g : Files} {order : List (Fin 4)}
  {k l : List Byte} {c : Command} {a b : Nat} {delta : Difference}

theorem registrationTrace (p : Policy) (o next : Order) (rev test : Bool)
    (io : matchesFiles f g) (fresh : g 5 = LocalStdioEffects.initial 5)
    (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (zero : Zero m 4384 16) (grant : Spare v m)
    (perm : order.Perm [0,1,2,3]) (first : Valid ⟨c.rows,1,1,k,l⟩) (more : 2 ≤ c.rows)
    (good : Valid c) (plan : Plan a b c.key c.val) :
    ∃ z u pre tail,
      let args := expected (count k l) c.insert a b c.key c.val
      let events := retained u next (count k l) c pre args tail
      Entered v z k l c ∧ Ready v u (count k l) a b c ∧
      (∃ h w, Eval p (rowStart v order o rev test k l c) m f () z h pre ∧
        Eval p (measured v order o rev test k l c delta) m g () z w pre) ∧
      (∀ h, Eval p (pair v a b c.key c.val) z h () u h args) ∧
      (∀ t r es, Eval p (plain v order o next rev test k l c a b) m f () t r es → es = events) ∧
      (∀ t r es, Eval p (observed v order o next rev test k l c a b delta) m g () t r es →
        es = events) := by
  obtain ⟨z,u,pre,args,tail,entry,ready,head,exec,left,right⟩ :=
    splitAtInputs p o next rev test io fresh different init zero grant perm first more good plan
  have bound : count k l ≤ 2 := by cases k <;> cases l <;> simp [count,LocalCPrepare.used]
  have exactList : args = pairEvents z (count k l) c.insert a b c.key c.val :=
    pairTrace entry.counts bound entry.carried.outside entry.flag plan.keyAt plan.valAt (exec f)
  rw [independent entry.carried.outside] at exactList
  subst args
  exact ⟨z,u,pre,tail,entry,ready,head,exec,left,right⟩

run_cmd do
  checkNativeProofAxioms ``registrationTrace

end NativeProof.LocalCReuse
