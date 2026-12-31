import HostTypedReadOrder
import HostTypedReadSound

/-! Evaluate the input clauses before the call, and the output clauses
    on return. Only facts from earlier read-free clauses and the call's
    input contract are available when checking an output position. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {v : View}
    {x y : Image} {a b e : Spec} {w : IntTy} {t : Schema.Ty} {sp : Span}

open HostLive
variable {bs : List UInt8} {ids : List Nat} {f : Func} {code : Raw.Block}
    {i : Nat} {args : List Value} {obs : Machine.Obs} {req : HostBox.Request obs}
    {answer : Answer Raw.Window (HostBox.Memory obs) Value}

theorem arguments (ok : check bs ids = some (p,r)) (idx : p.fns[i]? = some f)
    (has : f.body = some code) (good : Static.Admissible p f args) :
    Ordered p (interpretation p r) (before args) f.requires := by
  have info := inspected ok
  have all := (Bool.and_eq_true_iff.mp (info.2.2.2 _ _ idx _ has)).1
  apply ordered
  intro c mem first
  have base : Persistent (quantities args .unit (fun _ => 0)) (entryFacts p r f) := by
    intro env
    change Valid (quantities args .unit env) _
    exact combine (single (show Holds (quantities args .unit env) (.eq (.lit 2) (.lit 2)) from rfl))
      (combine (admitted good) (combine (admitted good)
        (combine (admitted good) (known info.2.1 initial first))))
  exact guardedPaths (i:=64) info.2.1 initial base vacuous (List.all_eq_true.mp all c mem)

theorem outputs (ok : check bs ids = some (p,r)) (idx : p.fns[req.fid]? = some f)
    (has : f.body = some code) (good : Static.Admissible p f req.args)
    (pre : Refinements.Precondition (interpretation p r) p f req.args)
    (run : HostReserve.enter p req = .success answer) :
    Ordered p (interpretation p r)
      (after f req.args answer.memory.host.calls.live.store answer.value) f.ensures := by
  have info := inspected ok
  have all := (Bool.and_eq_true_iff.mp (info.2.2.2 _ _ idx _ has)).2
  have loans := Execution.recovered idx run
  have spans := StaticFlow.LoanLengths.spans info.2.2.1 idx has good run
  have typed := Refinements.returnedType idx run
  apply ordered
  intro c mem first
  have base : Persistent (quantities req.args (image answer.value) (fun _ => 0))
      (exitFacts p r f) := by
    intro env
    change Valid (quantities req.args (image answer.value) env) _
    exact combine (current (entryValid info.2.1 good pre))
      (combine (returnedFacts typed) (known info.2.1 (returned good loans spans typed) first))
  exact guardedPaths (i:=64) info.2.1 (returned good loans spans typed) base vacuous
    (List.all_eq_true.mp all c mem)

#print axioms arguments
#print axioms outputs
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
