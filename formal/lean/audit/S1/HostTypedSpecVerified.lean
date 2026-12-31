import HostTypedSpecContracts
import HostTypedSpecSound

/-! Lift the expression theorem to the actual arguments, return and
    store. The checked refinement cases retain their strict field
    semantics. No view or sort hypotheses are supplied by callers. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Meaning} {r : Table} {t : Schema.Ty}
  {v : Value} {d : Image} {w : IntTy} {i j : Nat} {e a b : Spec} {view : View}
variable {γ : Scope} {f : Func} {args : List Value} {st : Store} {x y : Image}
    {sp : Span} {z : Binder}
variable {ids : List Nat} {code : Raw.Block} {bs : List UInt8} {c : Clause}

open HostLive
variable {obs : Machine.Obs} {req : HostBox.Request obs}
    {out : Answer Raw.Window (HostBox.Memory obs) Value}

def Verified (p : Schema.Program) (r : Table) (γ : Scope) (view : View) (e : Spec) : Prop :=
  e.ty = .Bool ∧ infer p r 64 γ e = true ∧ Sound p (interpretation p r) γ e ∧
    Rep p e.ty (@mean (interpretation p r) p view e) ∧
    @mean (interpretation p r) p view e = .bool true

theorem verified (defs : accepts p r = true) (ok : regular p r γ c = true)
    (plain : Refinements.ordinary c.prop = true) (valid : Fits p γ view)
    (yes : (@mean (interpretation p r) p view c.prop).yes) :
    Verified p r γ view c.prop := by
  have good := entry ok plain
  have shape := sound defs good.2
  exact ⟨good.1,good.2,shape,shape _ valid,yes⟩

theorem precondition (ok : check bs ids = some (p,r)) (idx : p.fns[i]? = some f)
    (has : f.body = some code) (good : Static.Admissible p f args)
    (pre : Refinements.Precondition (interpretation p r) p f args)
    (mem : c ∈ f.requires) :
    if Refinements.ordinary c.prop then
      Verified p r (before f) ⟨inputs args,inputs args,.unit,fun _ => .unit⟩ c.prop
    else ∃ arg, args[0]? = some arg ∧ Goal.exclusive f 0 = true ∧
      StatsRefinement.Valid p 2 arg ∧ Refinements.localRead arg c.prop = some true := by
  have info := inspected ok
  have parts := atBody info.2 idx has
  cases kind : Refinements.ordinary c.prop with
  | false => exact Refinements.incoming parts.1 idx good pre c mem kind
  | true =>
    have hit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp parts.2).1).2
    exact verified (WindowsMeaning.inspected info.1).2.1 (List.all_eq_true.mp hit c mem)
      kind (initial good) ((Refinements.pre pre).2 c mem)

theorem postcondition (ok : check bs ids = some (p,r)) (idx : p.fns[req.fid]? = some f)
    (has : f.body = some code) (good : Static.Admissible p f req.args)
    (run : HostReserve.enter p req = .success out)
    (post : Refinements.Postcondition (interpretation p r) p f req.args
      out.memory.host.calls.live.store out.value)
    (mem : c ∈ f.ensures) :
    let st := out.memory.host.calls.live.store
    if Refinements.ordinary c.prop then
      Verified p r (after f)
        ⟨finals f (inputs req.args) st,inputs req.args,image out.value,fun _ => .unit⟩ c.prop
    else
      (Goal.exclusive f 0 = true ∧ StatsRefinement.Valid p 2 (Goal.slot st 0) ∧
        Refinements.localRead (Goal.slot st 0) c.prop = some true) ∨
      (StatsRefinement.Valid p 2 out.value ∧ StatsConstructor.satisfied out.value c = some true) := by
  have info := inspected ok
  have parts := atBody info.2 idx has
  have use := post c mem
  dsimp only
  split
  · rename_i plain
    rw [if_pos plain] at use
    have hit := (Bool.and_eq_true_iff.mp parts.2).2
    have valid := finalView good (Execution.recovered idx run) (Refinements.returnedType idx run)
    exact verified (WindowsMeaning.inspected info.1).2.1 (List.all_eq_true.mp hit c mem) plain valid use
  rename_i special
  rw [if_neg special] at use
  exact use.imp And.right And.right

#print axioms verified
#print axioms precondition
#print axioms postcondition
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications
