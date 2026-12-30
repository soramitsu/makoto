import DataErasedArguments
import DataErasedChoice

/-! Pure, immutable proof locals. Arithmetic extends a mathematical
    integer binder. A machine integer copy also carries its range,
    justified by the source slot. Snapshot.capture emits definedness obligations
    before this rule extends the logical context. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Binding
open Schema Interleaved.Table.Transfer
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

def supported : Ty → Bool
  | .Int _ | .MathInt | .Bool => true
  | _ => false

/-- Reserve an empty proof slot. For temporary declarations only,
    the temporary number distinguishes copies, integers and predicates.
    This representation is never used as the source of the printer. -/
def reserve (d : LocalDecl) : LocalDecl :=
  if d.ghost && !d.isMutable then
    match d.ty with
    | .Int k => {d with origin := .Temp 0,ty := .Seq (.Int k)}
    | .MathInt => {d with origin := .Temp 1,ty := .Seq (.Int .U8)}
    | .Bool => {d with origin := .Temp 2,ty := .Seq (.Int .U8)}
    | _ => d
  else d

def logical (d : LocalDecl) : Ty :=
  match d.origin,d.ty with
  | .Temp 0,.Seq (.Int k) => .Int k
  | .Temp 1,.Seq (.Int .U8) => .MathInt
  | .Temp 2,.Seq (.Int .U8) => .Bool
  | _,_ => d.ty

def plain (d : LocalDecl) :=
  !d.ghost || (!d.isMutable && supported d.ty)

theorem roundtrip {d : LocalDecl} (only : d.ghost = true) (ok : plain d = true) :
    logical (reserve d) = d.ty ∧ ghostSlot (reserve d) = true := by
  simp only [plain,only,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨imm,h⟩ := ok
  cases ty : d.ty <;> rw [ty] at h <;> first | contradiction | simp [reserve,only,imm,ty,logical,ghostSlot]

def shape (f : Func) : Func := {f with locals := f.locals.map reserve}

def runtime (p : Program) : Program := {p with fns := p.fns.map shape}

def environment (f : Func) (entry : List (Option Term)) (σ : Sym) : Env :=
  let slots := (Ghost.locals f σ.binders σ.cur).zipIdx.map fun (slot,l) => do
    let d ← f.locals[l]?
    if slot.isNone && d.ghost && supported (logical d) then
      guard (f.params.length ≤ l ∧ d.isMutable = false ∧ σ.cur[l]? = some none)
      let x ← σ.binders.find? fun x => decide (x.role = .version l 0 ∧ x.ty = logical d)
      return .var x.name
    else slot
  ⟨slots,entry,none,[]⟩

def math : Term → Bool
  | .var (.free _ .MathInt) | .var (.free _ (.Int _)) => true
  | t => Interleaved.Table.Transfer.scalar t

def boolean : Term → Bool
  | .var (.free _ .Bool) | .test .. | .bnot _ | .node .Bool (.bool _) .nil => true
  | _ => false

def check (f : Func) (σ : Sym) (value : Spec) (t : Term) : Option Unit := do
  match value.ty with
  | .MathInt => guard (math t)
  | .Bool => guard (boolean t)
  | .Int k =>
    let .Local i := value.kind | none
    let d ← f.locals[i]?
    guard (d.ty = .Int k ∧ d.ghost = false ∧ (σ.cur[i]?).join = some t)
  | _ => none

def bind (p : Program) (f : Func) (n : Nat) (vers : List Nat)
    (σ : Sym) (entry : List (Option Term)) (dst : Nat) (value : Spec) : Option (Var × List Term) := do
  let d ← f.locals[dst]?
  guard (f.params.length ≤ dst ∧ d.ghost = true ∧ d.isMutable = false ∧ logical d = value.ty)
  guard (vers[dst]? = some 0 ∧ σ.cur[dst]? = some none)
  let t ← render p (environment f entry σ) false value
  guard (t.low n)
  check f σ value t
  let x : Var := ⟨n,value.ty,.version dst 0⟩
  let a := Term.var x.name
  let ws ← wf p value.ty a
  return (x,a.eq t :: ws)

variable [Meaning] {p : Program} {f : Func} {σ : Sym} {ρ : Valuation} {s : Store}
    {ℓ : Nat → Nat} {n dst : Nat} {vers : List Nat} {value : Spec} {t : Term}

theorem mathFit (ok : math t = true) (fine : Typed p ρ) :
    Fit p true .MathInt (t.val p ρ) := by
  unfold math at ok
  split at ok
  · rename_i i
    have h := fine i .MathInt (.int 0) .math
    rw [Term.valVar]
    generalize ρ (.free i .MathInt) = d at h ⊢
    cases h
    exact .math
  · rename_i i k
    have h := fine i (.Int k) (.int 0) (.int (by simp))
    rw [Term.valVar]
    generalize ρ (.free i (.Int k)) = d at h ⊢
    cases h
    exact .math
  obtain ⟨a,yes⟩ := Interleaved.Table.Transfer.integer (p := p) (ρ := ρ) ok
  rw [Term.val,yes]
  exact .math

theorem boolFit (ok : boolean t = true) (fine : Typed p ρ) :
    Fit p true .Bool (t.val p ρ) := by
  unfold boolean at ok
  split at ok <;> first | exact .bool | contradiction | skip
  rename_i i
  have h := fine i .Bool (.bool false) .bool
  rw [Term.valVar]
  generalize ρ (.free i .Bool) = d at h ⊢
  cases h
  exact .bool

theorem fits (ok : check f σ value t = some ()) (h : Holds p f ℓ ρ σ s) :
    Fit p true value.ty (t.val p ρ) := by
  unfold check at ok
  split at ok <;> try contradiction
  · rename_i ty
    rw [ty]
    exact mathFit (Static.guarded.mp ok) h.fine
  · rename_i ty
    rw [ty]
    exact boolFit (Static.guarded.mp ok) h.fine
  · rename_i k ty
    split at ok <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
    obtain ⟨d,decl,eq,_,read⟩ := ok
    obtain ⟨c,_,slot,_,fit,_⟩ := h.sim _ t read
    rw [decl] at slot
    cases slot
    rw [ty,← eq]
    exact fit

theorem learned {x : Var} {ws : List Term} {entry : List (Option Term)}
    (ok : bind p f n vers σ entry dst value = some (x,ws))
    (old : σ.low n = true) (h : Holds p f ℓ ρ σ s) :
    ∃ ρ', Agree n ρ ρ' ∧ Holds p f ℓ ρ' ⟨σ.binders ++ [x],σ.facts ++ ws,σ.cur⟩ s := by
  simp only [bind,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,_,_,t,_,_,low,⟨⟩,checked,_,known,rfl,rfl⟩ := ok
  have good := fits checked h
  let ρ' := ρ.with (.free n value.ty) (t.val p ρ)
  have same : Agree n ρ ρ' := Agree.refl.fresh (Nat.le_refl _)
  have prev := h.move old same (h.fine.with good.loose)
  refine ⟨ρ',same,prev.fine,fun w inside => ?_,prev.sim,prev.shape,prev.long⟩
  rcases List.mem_append.mp inside with before|added
  · exact prev.facts w before
  rcases List.mem_cons.mp added with rfl|inside
  · rw [Term.holdsEq,Term.valVar]
    simpa [ρ'] using Term.sameVal (p := p) low same
  · exact wfHolds known rfl (by simpa [ρ'] using good) w inside

#print axioms roundtrip
#print axioms mathFit
#print axioms boolFit
#print axioms fits
#print axioms learned
end Makoto.S1.Raw.Full.Goal.Erased.Binding
