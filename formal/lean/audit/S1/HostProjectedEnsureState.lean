import HostProjectedDutyPair

/-! Interpret a declaration's free names in the input list, return
    value and final slots, keeping old and exclusive versions distinct. -/
namespace Makoto.S1.HostReserve.Projected.Ensure
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {t : Store} {v : Full.Value} {args : List Full.Value}
    {σ τ μ δ : Goal.Sym} {ρ : Goal.Valuation} {gs hs : List Goal.Obligation} {n i : Nat}
    {entry : List (Option Goal.Term)} {out : Option Goal.Term} {cs : List Clause}
    {b : Goal.Var} {ws : List Goal.Term} {qs : List (Param × Nat)}

structure State (p : Schema.Program) (f : Func) (args : List Full.Value)
    (t : Store) (v : Full.Value) : Prop where
  supplied : Goal.Suits p f args
  typed : Static.Has p false f.ret v
  short : ∀ ty, f.ret = .Slice ty → v.children.length ≤ Goal.most p ty
  complete : Goal.Complete p f t
  spans : Goal.Spans p f args t

def output (t : Store) (v : Full.Value) (b : Goal.Var) : Goal.Image :=
  match b.role with
  | .result => Goal.image v
  | .version i _ => Goal.image (Goal.slot t i)
  | _ => .unit

def assign (args : List Full.Value) (t : Store) (v : Full.Value) (τ : Goal.Sym) :
    Goal.Valuation
  | .bound _ => .unit
  | .free j _ =>
    if j < args.length then Goal.inputs args j
    else ((τ.binders[j]?).map (output t v)).getD .unit

def view (f : Func) (args : List Full.Value) (t : Store) (v : Full.Value) : Goal.View :=
  ⟨Goal.finals f (Goal.inputs args) t,Goal.inputs args,Goal.image v,fun _ => .unit⟩

theorem named {ws' : List Goal.Var} (pos : args.length ≤ n) (len : σ.binders.length = n)
    (atSlot : τ.binders = (σ.binders ++ [b]) ++ ws') (id : b.id = n) :
    assign args t v τ b.name = output t v b := by
  subst n
  simp only [id,assign,if_neg (Nat.not_lt_of_le pos),atSlot,
    List.getElem?_append_left (show σ.binders.length < (σ.binders ++ [b]).length by simp),
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero,
    Option.map_some,Option.getD_some]

variable [Goal.Meaning]

def Ready (p : Schema.Program) (ρ : Goal.Valuation) (σ : Goal.Sym) :=
  Duty.Fits p ρ σ ∧ Edge.Satisfied p ρ σ.facts

theorem append (ready : Ready p ρ σ)
    (shape : Goal.wf p b.ty (.var b.name) = some ws) (fit : Goal.Fit p true b.ty (ρ b.name))
    (cur : List (Option Goal.Term)) :
    Ready p ρ ⟨σ.binders ++ [b],σ.facts ++ ws,cur⟩ := by
  constructor
  · intro x mem
    rcases List.mem_append.mp mem with old|new
    · exact ready.1 x old
    cases List.mem_singleton.mp new
    exact fit.loose
  intro h mem
  exact (List.mem_append.mp mem).elim (ready.2 h) (Goal.wfHolds (ρ := ρ) shape rfl fit h)

#print axioms named
#print axioms append
end Makoto.S1.HostReserve.Projected.Ensure
