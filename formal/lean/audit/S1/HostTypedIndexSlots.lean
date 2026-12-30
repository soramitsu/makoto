import HostTypedIndexWitness

/-! Reconstruct dimensions and argument values from a real call. The
    final view uses the restored slot only for exclusive loans. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {q : Quantities} {g h : List Fact} {s t u : Expr} {k : Int} {i : Nat}
variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {σ : Names} {post : Bool} {j : Nat}
variable {args : List Value} {out : Value} {store : Store} {d : Image}
    {ty : Schema.Ty} {c : Clause} {ids : List Nat} {code : Raw.Block}

def quantities (args : List Value) (d : Image) (slots : Nat → Int) : Quantities :=
  ⟨fun i => (inputs args i).num,fun i => (inputs args i).children.length,
    d.num,d.children.length,slots⟩

def before (args : List Value) : View := ⟨inputs args,inputs args,.unit,fun _ => .unit⟩

def after (f : Func) (args : List Value) (store : Store) (out : Value) : View :=
  ⟨finals f (inputs args) store,inputs args,image out,fun _ => .unit⟩

variable {slots : Nat → Int}

theorem initial : Context p f false emptyNames (quantities args d slots) (before args) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun h => by contradiction,fun h => by contradiction,fun h => by contradiction,
    fun _ _ h => by contradiction⟩

theorem imageSize (slice : Static.sliced p ty = true) (typed : Static.Has p false ty out) :
    (image out).children.length = out.children.length := by
  have shape : Static.Has p false (Static.strip p 64 ty) out := Static.stripHas.mpr typed
  unfold Static.sliced at slice
  cases kind : Static.strip p 64 ty <;> rw [kind] at slice shape <;> try contradiction
  cases shape with
  | gap bad => contradiction
  | slice => simp [image,Image.children,Value.children]

theorem restored (good : Static.Admissible p f args) (loans : Execution.Loans p f store)
    (spans : Goal.Spans p f args store) (len : length p f i = true) :
    (finals f (inputs args) store i).children.length = (inputs args i).children.length := by
  rw [finals]
  split
  · rename_i loan
    simp only [length,loan,Bool.not_true,Bool.false_or] at len
    obtain ⟨decl,atLocal,slice⟩ := (Option.any_eq_true ..).mp len
    obtain ⟨param,pos,mode⟩ := (Option.any_eq_true ..).mp loan
    have within : i < args.length := by
      rw [good.count]
      exact (List.getElem?_eq_some_iff.mp pos).choose
    have atArg := List.getElem?_eq_getElem within
    have owns : i ∈ Calls.mutsOf f := by
      rw [Calls.paramsMem]
      exact ⟨i,param,pos,of_decide_eq_true mode,by simp⟩
    have entry := Static.fitsHas (good.typed _ _ _ atArg atLocal)
    rw [inputs,atArg,Option.map_some,Option.getD_some,imageSize slice (loans _ owns _ atLocal),
      imageSize slice entry]
    exact spans i _ _ loan atArg atLocal slice
  rfl

theorem returned (good : Static.Admissible p f args) (loans : Execution.Loans p f store)
    (spans : Goal.Spans p f args store) (typed : Static.Has p false f.ret out) :
    Context p f true emptyNames (quantities args (image out) slots) (after f args store out) := by
  refine ⟨?_,fun _ _ => rfl,fun i len => ?_,fun _ _ => rfl,fun _ => rfl,fun _ => rfl,
    fun _ => stored typed,fun _ _ h => by contradiction⟩
  · intro i no
    simp only [after,quantities,finals,no,Bool.false_eq_true,if_false]
  exact congrArg Int.ofNat (restored good loans spans len)

#print axioms imageSize
#print axioms restored
#print axioms returned
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
