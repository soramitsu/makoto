import DataErasedTableEffects

/-! A call transfers to the projected callee block. Every other
    transition uses its ordinary control shape. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {k l : Spine Window} {c z : Config Window}

def projectOp : Raw.Op → Raw.Op
  | .call fid lock fold body => .call fid lock fold (body.map slotOf)
  | op => op

theorem invokeLayout (p : Program) (a : Advice) (i : Nat) (lock : Bool) :
    invoke (table p) a i lock = projectOp (invoke p a i lock) := by
  simp only [invoke,indexed]
  split
  · rfl
  cases p.fns[i]? with
  | none => rfl
  | some g =>
    simp only [Option.map_some,layout]
    cases g.body with
    | none => cases a.switches <;> rfl
    | some => rfl

theorem planEq (p : Program) (a : Advice) (x : Stmt) :
    plan (table p) a x = projectOp (plan p a x) := by
  obtain ⟨kind,site,span⟩ := x
  cases kind <;> first | rfl | exact invokeLayout p a _ _ | skip
  all_goals simp only [plan] <;> (try simp only [atom]) <;> (repeat' split) <;> rfl

theorem both (h : Linked c z) (b : Budget) (op : Raw.Op) :
    Together (act machine b c op) (act machine b z (projectOp op)) := by
  cases op <;> first | exact actions h b _ | skip
  case call =>
    cases h with
    | link live saved =>
      cases live with
      | link stack =>
        simp only [projectOp,act,sameDepth saved]
        split
        · exact .link (.link (.link stack) saved)
        · exact .link (.link (.link (.block (.projected _) .nil)) (.cons (.link stack) saved))

theorem playTable (h : Linked c z) (b : Budget) {x y : Raw.Op} (op : PairedPlan x y) :
    Together (act machine b c x) (act machine b z (projectOp y)) := by
  cases op with
  | same => exact both h b _
  | entered => exact play h b (.entered _)
  | iteration => exact play h b (.iteration _)

theorem presentTable (h : Linked c z) (tail : Chain k l) (p : Program) (b : Budget) (a : Advice)
    {x y : Stmt} {x' y' : Window} (pairing : Slice x' y')
    (lock : locking y = locking x) (op : PairedPlan (plan p a x) (plan p a y)) :
    Together (fetch machine p b a c k (some (x,x'))) (fetch machine (table p) b a z l (some (y,y'))) := by
  cases h with
  | link live saved =>
    cases live with
    | link stack =>
      simp only [fetch,lock,planEq p a y]
      split
      · exact .link (.link (.link stack) saved)
      split
      · exact .link (.link (.link (.block pairing tail)) saved)
      · exact playTable (.link (.link (.block pairing tail)) saved) b op

theorem nextTable (h : Linked c z) (p : Program) (b : Budget) (a : Advice) :
    Together (step machine p b a c) (step machine (table p) b a z) := by
  cases h with
  | link live saved =>
    cases live with
    | link stack =>
      cases stack with
      | nil => exact .link (.link (.link .nil) saved)
      | loop x q first tail => exact phases (.link (.link (.loop _ _ _ tail)) saved) tail b a x q
      | repeated x q first tail =>
        exact projectedPhases (.link (.link (.repeated _ _ _ tail)) saved) tail b a x q
      | @block w other k l cursor tail =>
        simp only [step,dispatch]
        cases cursor with
        | same =>
          cases machine.fetch w with
          | none => exact .link (.link (.link tail) saved)
          | some pair =>
            obtain ⟨x,v⟩ := pair
            exact presentTable (.link (.link (.block (.same _) tail)) saved) tail p b a (.same _) rfl (.same _)
        | projected =>
          rw [mapped]
          cases machine.fetch w with
          | none => exact .link (.link (.link tail) saved)
          | some pair =>
            obtain ⟨x,v⟩ := pair
            simp only [Option.map_some]
            have ops := planned p a x
            exact presentTable (.link (.link (.block (.projected _) tail)) saved) tail p b a
              (.projected _) ops.1 ops.2


#print axioms planEq
#print axioms both
#print axioms nextTable
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
