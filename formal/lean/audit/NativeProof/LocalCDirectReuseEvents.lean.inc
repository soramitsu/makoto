import LocalCDirectReuse

/-!
Locate the second registrations in both complete retained event lists.
The previous command supplies the actual starting state. Exactly the
input operations intervene between that prefix and record_inputs.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Event Eval matchesFiles)
open LocalCEnter (Order)
open LocalCPrepare (Initial Valid Command count)
open LocalCAppend (Spare)
open LocalCTableInit (Zero)
open LocalCGuardLog (Difference)
open LocalCHash (joinEval)
open LocalCLookup (unique)

variable {v : Visible} {m : Memory} {f g : Files} {order : List (Fin 4)}
  {k l : List Byte} {c : Command} {a b : Nat} {delta : Difference}

def retained (u : Memory) (next : Order) (base : Nat) (c : Command)
    (pre args tail : List Event) :=
  (pre ++ args) ++ (recordEvents u next.record base c.insert c.key c.val ++ tail)

theorem splitAtInputs (p : Policy) (o next : Order) (rev test : Bool) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (zero : Zero m 4384 16) (grant : Spare v m)
    (perm : order.Perm [0,1,2,3]) (first : Valid ⟨c.rows,1,1,k,l⟩) (more : 2 ≤ c.rows)
    (good : Valid c) (plan : Plan a b c.key c.val) :
    ∃ z u pre args tail,
      Entered v z k l c ∧ Ready v u (count k l) a b c ∧
      (∃ h w, Eval p (rowStart v order o rev test k l c) m f () z h pre ∧
        Eval p (measured v order o rev test k l c delta) m g () z w pre) ∧
      (∀ h, Eval p (pair v a b c.key c.val) z h () u h args) ∧
      (∀ t r es, Eval p (plain v order o next rev test k l c a b) m f () t r es →
        es = retained u next (count k l) c pre args tail) ∧
      (∀ t r es, Eval p (observed v order o next rev test k l c a b delta) m g () t r es →
        es = retained u next (count k l) c pre args tail) := by
  obtain ⟨_,_,_,_,u,h,w,_,state,raw,ran,same,_⟩ :=
    installed p o rev test io fresh different init zero grant perm first more good plan
  obtain ⟨z,h',w',pre,entered,left,right,run⟩ := state.path
  obtain ⟨args,exec⟩ := run.exec
  have one := joinEval left (exec h')
  have two := joinEval right (exec w')
  have lEq := (unique one raw).2.2.1
  have rEq := (unique two ran).2.2.1
  subst h' w'
  have bound : count k l ≤ 2 := by cases k <;> cases l <;> simp [count,LocalCPrepare.used]
  have ready := state.ready
  have counts := ready.registry.ids.counts
  obtain ⟨r,s,recL,recR,files,_⟩ := recordTrace next.record counts.stat counts.live ready.drops
    ready.flag bound plan ready.registry.left ready.registry.right p h w same
  obtain ⟨_,_,_,tail,_,_,endL,endR,_⟩ :=
    secondLookup p next.lookup files different counts.stat ready.flag good.flag ready.row
      counts.tick ready.outside ready.table ready.owners ready.registry.left
  have original := joinEval one (joinEval recL endL)
  have observedRun := joinEval two (joinEval recR endR)
  exact ⟨z,u,pre,args,tail,entered,ready,⟨_,_,left,right⟩,exec,
    fun _ _ _ e => (unique e original).2.2.2,fun _ _ _ e => (unique e observedRun).2.2.2⟩

run_cmd do
  checkNativeProofAxioms ``splitAtInputs

end NativeProof.LocalCReuse
