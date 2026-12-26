import DataGoalSpec

/-! A proof-only snapshot of a slice. Core's executable local table is
    unchanged. Only specification expressions can refer to the fresh
    binder, whose carrier is the list already used for the source slice. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false

namespace Ghost

/-- The sequence condition has no length premise. The slice carrier gives
    the same list of elements and its existing interpretation in Lean. -/
def bind (p : Program) (f : Func) (n : Nat) (vers : List Nat) (cur : List (Option Term))
    (dst : Nat) (value : Spec) : Option (Var × List Term) := do
  let (src,t) ← Static.snapshotView f dst value
  guard (vers[dst]? = some 0 ∧ cur[dst]? = some none)
  let v ← (cur[src]?).join
  let x : Var := ⟨n,.Slice t,.version dst 0⟩
  let a := Term.var x.name
  let ws ← told p (.Seq t) a
  return (x,a.eq v :: ws)

/-- A specification can see the snapshot. Ordinary operands continue to
    look up the slot in the original executable environment. -/
def locals (f : Func) (xs : List Var) (cur : List (Option Term)) : List (Option Term) :=
  cur.zipIdx.map fun (slot,l) =>
    match f.locals[l]? with
    | some ⟨_,.Seq (.Int k),true,false,_⟩ =>
      if slot.isNone && decide (f.params.length ≤ l) then
        (xs.find? fun x => decide (x.role = .version l 0 ∧ x.ty = .Slice (.Int k))).map fun x => .var x.name
      else none
    | some ⟨_,_,true,_,_⟩ => none
    | _ => slot

end Ghost
end Makoto.S1.Raw.Full.Goal
