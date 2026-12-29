import ValidatorBridgeLinearityValues
import DataStaticFlow

/-! A projection in a bounded local cannot lead to an unbounded
    type. Refinement bases, inactive variants and the slice returned
    by a range stay inside the same depth bound. -/
namespace Makoto.S1.ValidatorBridge.Linearity.Drops
open Schema Raw.Full Raw.Full.Static
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Program} {f : Func} {t u : Ty} {st z : St} {q : Place}
  {n i k : Nat} {ts : List Ty}

theorem deeper (small : bounded p n t = true) : bounded p (n+1) t = true := by
  induction n generalizing t with
  | zero => simp [bounded] at small
  | succ n ih =>
    cases t <;> simp only [bounded] at small ⊢ <;> try contradiction
    case Struct i =>
      split at small <;> try contradiction
      simp only [List.all_eq_true] at small ⊢
      exact fun x member => ih (small x member)
    case Enum i =>
      split at small <;> try contradiction
      simp only [List.all_eq_true] at small ⊢
      exact fun ts member x inside => ih (small ts member x inside)
    case Refined i =>
      split at small <;> try contradiction
      exact ih small
    all_goals exact ih small

theorem stripped (small : bounded p n t = true) (depth : Nat) :
    bounded p n (strip p depth t) = true := by
  induction depth generalizing t with
  | zero => exact small
  | succ depth ih =>
    unfold strip
    split <;> try exact small
    rename_i i eq
    cases eq
    split <;> try exact small
    rename_i d atI
    apply ih
    cases n with
    | zero => simp [bounded] at small
    | succ n =>
      simp only [bounded,atI] at small
      exact deeper small

theorem field {fs : List FieldDef} {d : FieldDef} (small : bounded p (n+1) t = true)
    (shape : fields p t = some fs) (atI : fs[i]? = some d) : bounded p n d.ty = true := by
  have view := stripped small 64
  unfold fields at shape
  split at shape <;> try contradiction
  rename_i j eq
  split at shape <;> try contradiction
  rename_i spec found
  cases shape
  simp only [eq,bounded,found,List.all_eq_true] at view
  exact view d (List.mem_of_getElem? atI)

theorem element {len : Option Nat} (small : bounded p (n+1) t = true)
    (shape : Static.row p t = some (u,len)) : bounded p n u = true := by
  have view := stripped small 64
  unfold Static.row at shape
  split at shape <;> try contradiction
  all_goals
    rename_i eq
    cases shape
    rw [eq] at view
    exact view

theorem alternative (small : bounded p (n+1) t = true)
    (shape : Static.payload p t k = some ts) (atI : ts[i]? = some u) : bounded p n u = true := by
  have view := stripped small 64
  have mem := List.mem_of_getElem? atI
  unfold Static.payload at shape
  split at shape <;> try contradiction
  · rename_i x eq
    rw [eq] at view
    split at shape
    · cases shape; simp at mem
    split at shape <;> try contradiction
    cases shape
    obtain rfl := List.mem_singleton.mp mem
    exact view
  · rename_i j eq
    split at shape <;> try contradiction
    rename_i d found
    split at shape <;> try contradiction
    cases shape
    simp only [eq,bounded,found,List.all_eq_true] at view
    cases tag : d.payloads[k]? with
    | none => simp [tag] at mem
    | some row =>
      simp only [tag,Option.getD_some] at mem
      exact view row (List.mem_of_getElem? tag) u mem

theorem projection {ok : List Proj → Proj → Option Nat → Bool} {pre r : List Proj}
    (path : follow p ok pre t r = some u) (small : bounded p (n+1) t = true) :
    bounded p (n+1) u = true := by
  fun_induction follow p ok pre t r
  case case1 => cases path; exact small
  case case2 pre ty i r ih =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at path
    obtain ⟨_,shape,d,atI,next⟩ := path
    exact ih d next (deeper (field small shape atI))
  case case3 pre ty r child shape ih =>
    have view := stripped small 64
    rw [shape] at view
    exact ih path (deeper view)
  case case4 => contradiction
  case case5 pre ty d r ih =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at path
    obtain ⟨v,_,shape,_,_,next⟩ := path
    exact ih v next (deeper (element small shape))
  case case6 pre ty k i r ih =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at path
    obtain ⟨_,_,_,shape,v,atI,next⟩ := path
    exact ih v next (deeper (alternative small shape atI))
  case case7 => contradiction

#print axioms projection
end Makoto.S1.ValidatorBridge.Linearity.Drops
