import DataCallStoreView

/-! Build the same terms for every visit to a call site. Every local
    name binds a value of the declared carrier. Two fresh names hold
    the size and capacity of the first argument if it is a vector. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def slot (p : Program) (x : LocalDecl × Nat) : Option Var :=
  if supported p x.1.ty then some ⟨x.2,x.1.ty,.version x.2 0⟩ else none

def sizeVar (f : Func) : Var :=
  ⟨f.locals.length,.Int .Usize,.logical 0 "size"⟩

def capVar (f : Func) : Var :=
  ⟨f.locals.length+1,.Int .Usize,.logical 1 "capacity"⟩

def vector (f : Func) : Measures := ⟨.var (sizeVar f).name,.var (capVar f).name⟩

def symbols (p : Program) (f : Func) (facts : List Term) : Sym :=
  { cur := f.locals.zipIdx.map (fun x => (slot p x).map fun v => .var v.name),
    binders := f.locals.zipIdx.filterMap (slot p) ++ [sizeVar f,capVar f],
    facts := facts }

def dimensions (s : Store) : List Arg → Nat × Nat
  | .Mut q::_ =>
    match Full.view s q false with
    | some (.node (.vec _ c) xs) => (xs.length,c)
    | _ => (0,0)
  | _ => (0,0)

def valuation (f : Func) (s : Store) (args : List Arg) : Valuation
  | .free i ty =>
    if i < f.locals.length then read ty ((s.locals[i]?).getD empty) else
    let d := dimensions s args
    .int (if i = f.locals.length then d.1 else d.2)
  | .bound _ => .unit

variable [Meaning] {p : Program} {f : Func} {s : Store} {st : Static.St}
  {d : LocalDecl} {i : Nat} {args : List Arg} {facts : List Term}

omit [Meaning] in
theorem actual (model : Static.Models p f st s)
    (decl : f.locals[i]? = some d) (known : supported p d.ty = true) :
    ∃ v, s.locals[i]? = some v ∧
      Fit p true d.ty (valuation f s args (.free i d.ty)) ∧
      Goal.Sees (valuation f s args (.free i d.ty)) v := by
  have valid := (List.getElem?_eq_some_iff.mp decl).choose
  have found := List.getElem?_eq_getElem (show i < s.locals.length from model.size.symm ▸ valid)
  refine ⟨_,found,?_⟩
  simp only [valuation,if_pos valid,found,Option.getD_some]
  exact faithful known (model.typed i _ d found decl)

theorem sim (model : Static.Models p f st s) :
    Sim p f (valuation f s args) (symbols p f facts).cur s := by
  intro i a at'
  simp only [symbols,List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add] at at'
  cases decl : f.locals[i]? with
  | none => rw [decl] at at'; contradiction
  | some d =>
    rw [decl] at at'
    simp only [Option.map_some,Option.join_some,slot] at at'
    split at at' <;> try contradiction
    rename_i known
    cases at'
    obtain ⟨v,found,good,seen⟩ := actual (args := args) model decl known
    exact ⟨d,v,decl,found,good,seen⟩

theorem binders (model : Static.Models p f st s) :
    ∀ v ∈ (symbols p f facts).binders, Fit p false v.ty (valuation f s args v.name) := by
  intro v mem
  simp only [symbols,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with localVar | rfl | rfl
  · obtain ⟨⟨d,i⟩,hit,at'⟩ := List.mem_filterMap.mp localVar
    unfold slot at at'
    split at at' <;> try contradiction
    rename_i known
    cases at'
    obtain ⟨_,_,good,_⟩ := actual (args := args) model (List.mem_zipIdx_iff_getElem?.mp hit) known
    exact good.loose
  · simp only [sizeVar,valuation,Nat.lt_irrefl,if_false]
    exact .int (by simp)
  · simp only [capVar,valuation,Nat.not_succ_lt_self,if_false]
    exact .int (by simp)

theorem measured (f : Func) (s : Store) (args : List Arg) (op : HeapOp) :
    (vector f).Agree p (valuation f s args) s op args := by
  intro _ q rest id cap xs same found
  subst args
  simp [vector,sizeVar,capVar,valuation,dimensions,found,Nat.not_succ_lt_self]

#print axioms sim
#print axioms binders
#print axioms measured
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
