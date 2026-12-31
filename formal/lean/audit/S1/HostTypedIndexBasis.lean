import HostTypedIndexCheck
import HostTypedIndexSlots

/-! The numerical basis uses typed arguments, fixed-size results and
    the first clause in each list only when that clause has no reads.
    It never assumes the truth of a sequence read to prove its bound. -/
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

variable {slots : Nat → Int} {cs : List Clause}

def parameterFacts (f : Func) (i : Nat) : List Fact :=
  match parameter f i with
  | some (.Int .Usize) => [.le (.lit 0) (.arg i)]
  | some (.Array (.Int .U8) 2) => [.eq (.len i) (.lit 2)]
  | _ => []

def resultFacts (f : Func) : List Fact :=
  if f.ret = .Array (.Int .U8) 2 then [.eq .extent (.lit 2)] else []

def leading (p : Schema.Program) (r : Table) (f : Func) (post : Bool) : List Clause → List Fact
  | [] => []
  | c::_ => if clear c.prop && Refinements.ordinary c.prop then
      infer p r f post 16 emptyNames c.prop else []

def entryFacts (p : Schema.Program) (r : Table) (f : Func) :=
  [Fact.eq (.lit 2) (.lit 2)] ++ (parameterFacts f 0 ++ (parameterFacts f 1 ++
    (parameterFacts f 2 ++ leading p r f false f.requires)))

def exitFacts (p : Schema.Program) (r : Table) (f : Func) :=
  entryFacts p r f ++ (resultFacts f ++ leading p r f true f.ensures)

theorem arraySize (ty : Rep p (.Array (.Int .U8) 2) d) : (d.children.length : Int) = 2 := by
  obtain ⟨xs,rfl,shape⟩ := viewed (w:=.U8) rfl ty
  simp only [row,Image.children,List.length_map,shape 2 rfl]
  rfl

theorem admitted (good : Static.Admissible p f args) :
    Valid (quantities args d slots) (parameterFacts f i) := by
  unfold parameterFacts
  split <;> try exact vacuous
  · rename_i read
    obtain ⟨size,decl,atLocal,ty,_⟩ := parameterAt read
    have pos : i < args.length := by rw [good.count]; exact size
    have atArg := List.getElem?_eq_getElem pos
    have typed := Static.fitsHas (good.typed _ _ _ atArg atLocal)
    rw [ty] at typed
    apply single
    change 0 ≤ (inputs args i).num
    rw [inputs,atArg,Option.map_some,Option.getD_some]
    generalize args[i] = x at typed ⊢
    cases typed with
    | gap bad => contradiction
    | @number _ n range =>
      simpa only [image,label,Option.getD_some,Image.num] using unsigned range
  rename_i read
  exact single (arraySize (actual good read))

theorem returnedFacts (typed : Static.Has p false f.ret out) :
    Valid (quantities args (image out) slots) (resultFacts f) := by
  unfold resultFacts
  split <;> try exact vacuous
  rename_i arr
  rw [arr] at typed
  exact single (arraySize (stored typed))

theorem leadingValid (defs : accepts p r = true) (ok : Context p f post emptyNames q v)
    (yes : ∀ c ∈ cs, Refinements.ordinary c.prop = true →
      (@mean (interpretation p r) p v c.prop).yes) :
    Valid q (leading p r f post cs) := by
  cases cs with
  | nil => exact vacuous
  | cons c cs =>
    rw [leading]
    split <;> try exact vacuous
    rename_i plain
    exact inferred defs ok (yes c List.mem_cons_self (Bool.and_eq_true_iff.mp plain).2)

theorem entryValid (defs : accepts p r = true) (good : Static.Admissible p f args)
    (pre : Refinements.Precondition (interpretation p r) p f args) :
    Persistent (quantities args d slots) (entryFacts p r f) := by
  intro env
  change Valid (quantities args d env) _
  exact combine (single (show Holds (quantities args d env) (.eq (.lit 2) (.lit 2)) from rfl))
    (combine (admitted good) (combine (admitted good)
      (combine (admitted good)
        (leadingValid defs initial (fun c inPre _ => (Refinements.pre pre).2 c inPre)))))

theorem exitValid (defs : accepts p r = true) (good : Static.Admissible p f args)
    (pre : Refinements.Precondition (interpretation p r) p f args)
    (loans : Execution.Loans p f store) (spans : Goal.Spans p f args store)
    (typed : Static.Has p false f.ret out)
    (promised : Refinements.Postcondition (interpretation p r) p f args store out) :
    Persistent (quantities args (image out) slots) (exitFacts p r f) := by
  intro env
  change Valid (quantities args (image out) env) _
  refine combine (current (entryValid defs good pre))
    (combine (returnedFacts typed) (leadingValid defs (returned good loans spans typed) ?_))
  intro c mem yes
  have use := promised c mem
  rw [if_pos yes] at use
  exact use

#print axioms entryValid
#print axioms exitValid
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
