import HostTypedSpecCarrier
import HostTypedMeaningSumPost

/-! Check parameter positions and original declarations before
    interpreting any occurrence of a local. The entry snapshot stays
    fixed when a binder is opened or an old expression is evaluated. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Meaning} {r : Table} {t : Schema.Ty}
  {v : Value} {d : Image} {w : IntTy} {i j : Nat} {e a b : Spec} {view : View}

structure Scope where
  param : Nat → Option Schema.Ty
  result : Option Schema.Ty
  bound : Nat → Option Schema.Ty := fun _ => none

structure Fits (p : Schema.Program) (γ : Scope) (v : View) : Prop where
  cur : ∀ i t, γ.param i = some t → Rep p t (v.cur i)
  old : ∀ i t, γ.param i = some t → Rep p t (v.old i)
  result : ∀ t, γ.result = some t → Rep p t v.result
  bound : ∀ i t, γ.bound i = some t → Rep p t (v.bound i)

def Scope.bind (γ : Scope) (i : Nat) (t : Schema.Ty) : Scope :=
  {γ with bound := fun j => if j = i then some t else γ.bound j}

def parameter (f : Func) (i : Nat) : Option Schema.Ty := do
  let param ← f.params[i]?
  let decl ← f.locals[i]?
  guard (param.localId = i ∧ param.mode ≠ .Ghost ∧ decl.ghost = false ∧
    (exclusive f i = true → i ∈ Calls.mutsOf f))
  return decl.ty

def before (f : Func) : Scope := ⟨parameter f,none,fun _ => none⟩
def after (f : Func) : Scope := ⟨parameter f,some f.ret,fun _ => none⟩

variable {γ : Scope} {f : Func} {args : List Value} {st : Store} {x y : Image}

theorem saved (ok : Fits p γ view) : Fits p γ {view with cur := view.old} :=
  ⟨ok.old,ok.old,ok.result,ok.bound⟩

theorem bound (ok : Fits p γ view) (h : Rep p t d) :
    Fits p (γ.bind i t) (view.bind i d) := by
  refine ⟨ok.cur,ok.old,ok.result,fun j u read => ?_⟩
  by_cases equal : j = i
  · simp only [Scope.bind,equal,if_true,Option.some.injEq] at read
    subst u
    simpa only [View.bind,equal,if_true] using h
  simp only [Scope.bind,View.bind,if_neg equal] at read ⊢
  exact ok.bound _ _ read

theorem parameterAt (read : parameter f i = some t) :
    i < f.params.length ∧ ∃ decl, f.locals[i]? = some decl ∧ decl.ty = t ∧
      decl.ghost = false ∧ (exclusive f i = true → i ∈ Calls.mutsOf f) := by
  simp only [parameter,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at read
  obtain ⟨q,first,d,localDecl,_,⟨_,_,plain,loan⟩,ty⟩ := read
  exact ⟨(List.getElem?_eq_some_iff.mp first).choose,d,localDecl,ty,plain,loan⟩

theorem actual (good : Static.Admissible p f args) (read : parameter f i = some t) :
    Rep p t (inputs args i) := by
  obtain ⟨size,d,localDecl,rfl,_⟩ := parameterAt read
  have pos : i < args.length := by rw [good.count]; exact size
  have entry := List.getElem?_eq_getElem pos
  rw [inputs,entry]
  exact stored (Static.fitsHas (good.typed _ _ _ entry localDecl))

theorem initial (good : Static.Admissible p f args) :
    Fits p (before f) ⟨inputs args,inputs args,.unit,fun _ => .unit⟩ :=
  ⟨fun _ _ => actual good,fun _ _ => actual good,fun _ h => by contradiction,
    fun _ _ h => by contradiction⟩

theorem finalView (good : Static.Admissible p f args) (loans : Execution.Loans p f st)
    (ret : Static.Has p false f.ret v) :
    Fits p (after f) ⟨finals f (inputs args) st,inputs args,image v,fun _ => .unit⟩ := by
  refine ⟨fun j ty read => ?_,fun _ _ => actual good,?_,fun _ _ h => by contradiction⟩
  · change parameter f j = some ty at read
    change Rep p ty (finals f (inputs args) st j)
    rw [finals]
    split
    · rename_i loan
      obtain ⟨_,d,found,rfl,_,back⟩ := parameterAt read
      exact stored (loans _ (back loan) _ found)
    exact actual good read
  intro ty read
  change some f.ret = some ty at read
  cases read
  exact stored ret

#print axioms bound
#print axioms parameterAt
#print axioms initial
#print axioms finalView
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications
