import DataErasedCurrencyVerify
import DataErasedVarintPublicBytes

/-! Check the public declaration against canonical Core. The parameter
    modes and return type, one precondition, and five postconditions
    are checked both before projection and in the proof table. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Currency
open Schema Interleaved
open Varint (x)
open Varint.Public (agrees)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7100000
attribute [local instance] money

def capacity := [Formatter.room (x 0) (x 1)]

def output :=
  let m := x 0
  let s := x 1
  let n := x 8
  let data := Formatter.fields s n
  [Formatter.limit m n s,Formatter.canonical data,(Formatter.amount data).eq m,n.le (.int 40),
    (Formatter.region s n).eq (.part (x 5) n (.len s))]

def params := [Param.mk 0 .Value,⟨1,.RefMut⟩]

def modes : List Param → Bool
  | [⟨0,.Value⟩,⟨1,.RefMut⟩] => true
  | _ => false

theorem parameters {ps : List Param} (ok : modes ps = true) : ps = params := by
  unfold modes at ok
  split at ok
  · rfl
  · contradiction

def signature (p : Program) (f : Func) :=
  decide (modes f.params = true ∧ f.ret = .Int .Usize ∧ f.mayDiverge = false ∧
    (f.locals[0]?).map LocalDecl.ty = some (.Int .U128) ∧
    (f.locals[1]?).map LocalDecl.ty = some (.Slice (.Int .U8))) &&
    agrees p f.requires capacity && agrees p f.ensures output

def inspect (bs : List UInt8) (fuel : Nat) : Option (Program × Func × Block) := do
  let (p,_) ← verify bs fuel
  let f ← p.fns[10]?
  let code ← f.body
  _root_.guard (signature p f && signature (project p) (Table.layout f) && wide (project p))
  return (p,f,code)

variable {p : Program} {f : Func} {v : View} {cs : List Clause} {ts : List Term}

private theorem showsAll : Shows p (Varint.Public.assign v) Varint.Public.slots v := by
  constructor
  · intro l t ok
    match l with
    | 0 | 1 | 2 | 3 | _+4 => simp [Varint.Public.slots] at ok <;> subst t <;> rfl
  · intro l t ok
    match l with
    | 0 | 1 | 2 | 3 | _+4 => simp [Varint.Public.slots] at ok <;> subst t <;> rfl
  · intro t ok; simp [Varint.Public.slots] at ok; subst t; rfl
  · simp [Varint.Public.slots]

theorem matched (ok : agrees p cs ts = true) :
    (∀ c ∈ cs, (mean p v c.prop).yes) ↔ ∀ t ∈ ts, t.holds p (Varint.Public.assign v) := by
  have same := of_decide_eq_true ok
  constructor
  · intro all t mem
    have got := List.mem_map_of_mem (f := some) mem
    rw [← same] at got
    obtain ⟨c,inside,eq⟩ := List.mem_map.mp got
    have right : t.holds p (Varint.Public.assign v) ↔ _ := renders c.prop showsAll eq
    exact right.mpr (all c inside)
  · intro all c mem
    have got := List.mem_map_of_mem (f := fun d : Clause => render p Varint.Public.slots true d.prop) mem
    rw [same] at got
    obtain ⟨t,inside,eq⟩ := List.mem_map.mp got
    have right : t.holds p (Varint.Public.assign v) ↔ _ := renders c.prop showsAll eq.symm
    exact right.mp (all t inside)

#print axioms matched
end Makoto.S1.Raw.Full.Goal.Erased.Currency
