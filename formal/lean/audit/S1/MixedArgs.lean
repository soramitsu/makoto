import SchemaSyntax
import DynamicFrame

/-! Project a validated ordinary Core call into runtime bindings. Keep each
formal's declared local ID, including gaps for ghost parameters. The type
checker owns referent compatibility, mutability, Copy declarations and
scratch effects. The adapter checks arity, modes, scalar literal widths,
slice views, and availability of evaluated constants and scratch space. -/
namespace Makoto.S1.Mixed
open Loans

structure Plan where
  id : Nat
  dst : Option Nat
  values : List (Nat × Operand)
  loans : List Loan
  supplied : List (Nat × Value) := []

structure Resources where
  types : List Schema.TypeDef := []
  constants : Frame := fun _ => none
  scratchBytes : Nat := 0

def project : Schema.Proj → Proj
  | .Field i => .field i
  | .Deref => .deref
  | .Index i => .index i
  | .Range l h => .range l h
  | .Variant i => .variant i

def place (p : Schema.Place) : Place := ⟨p.localId,p.proj.map project⟩

def machine : Schema.IntTy → Ty
  | .U8 => .u8
  | .U16 => .u16
  | .U32 => .u32
  | .U64 => .u64
  | .Usize => .usize
  | .I8 => .i8
  | .I16 => .i16
  | .I32 => .i32
  | .I64 => .i64
  | .I128 => .i128
  | .U128 => .u128

private def base (r : Resources) : Nat → Schema.Ty → Option Schema.Ty
  | 0,_ => none
  | fuel+1,.Refined k => do
    let .Refine ty ← r.types[k]? | none
    base r fuel ty.base
  | _+1,t => some t

private def literal : Schema.ConstVal → Schema.Ty → Option Operand
  | .Unit,.Unit => some (.const .unit)
  | .Bool b,.Bool => some (.const (.scalar (.flag b)))
  | .Int text t,.Int u => do
    guard (t == u)
    let n ← text.toInt?
    guard (toString n == text && decide ((machine t).Fits n))
    return .const (.num (machine t) n)
  | _,_ => none

inductive Part where
  | val (formal : Nat) (arg : Operand)
  | ref (l : Loan)
  | provided (formal : Nat) (v : Value)

def Part.formal : Part → Nat
  | .val n _ | .provided n _ => n
  | .ref l => l.formal

def splitArgs (id : Nat) (dst : Option Nat) (xs : List Part) : Plan where
  id := id
  dst := dst
  values := xs.filterMap fun | .val i o => some (i,o) | _ => none
  loans := xs.filterMap fun | .ref l => some l | _ => none
  supplied := xs.filterMap fun | .provided i x => some (i,x) | _ => none

def active (f : Schema.Func) := f.params.filter fun p => p.mode != .Ghost

private def typedPart (f : Schema.Func) (r : Resources) (param : Schema.Param) (a : Schema.Arg) :
    Option {q : Part // q.formal = param.localId} := do
  let n := param.localId
  let decl ← f.locals[n]?
  guard (!decl.ghost)
  let ty ← base r (r.types.length+1) decl.ty
  let slice := match ty with | .Slice _ => true | _ => false
  match param.mode,a with
  | .Value,.Value (.Move i) => return ⟨.val n (.move i),rfl⟩
  | .Value,.Value (.Copy i) => return ⟨.val n (.copy i),rfl⟩
  | .Value,.Value (.Const c) => return ⟨.val n (← literal c ty),rfl⟩
  | .Ref,.Shared p => return ⟨.ref ⟨n,place p,false,slice⟩,rfl⟩
  | .RefMut,.Mut p => return ⟨.ref ⟨n,place p,true,slice⟩,rfl⟩
  | .Ref,.Const i =>
    let x ← readSlot r.constants i
    if slice then return ⟨.provided n (.array (← x.elems)),rfl⟩
    return ⟨.provided n x,rfl⟩
  | .RefMut,.Scratch bytes =>
    let .Slice (.Int .U8) := ty | none
    guard (0 < bytes && bytes ≤ 67108864)
    return ⟨.provided n (.array (List.replicate bytes (.num .u8 0))),rfl⟩
  | _,_ => none

def part (f : Schema.Func) (r : Resources) (param : Schema.Param) (a : Schema.Arg) :=
  (typedPart f r param a).map Subtype.val

private def parts (f : Schema.Func) (r : Resources) :
    List Schema.Param → List Schema.Arg → Option (List Part)
  | [],[] => some []
  | p :: ps,a :: as => return (← part f r p a) :: (← parts f r ps as)
  | _,_ => none

def allocated (args : List Schema.Arg) :=
  (args.map fun | .Scratch n => n | _ => 0).sum

def decode (target : Schema.Func) (id : Nat) (args : List Schema.Arg) (dst : Option Nat)
    (resources : Resources := {}) : Option Plan := do
  guard (target.intrinsic.isNone && allocated args ≤ resources.scratchBytes)
  guard ((target.params.map Schema.Param.localId).Nodup)
  let xs ← parts target resources (active target) args
  return splitArgs id dst xs

def atCall (p : Schema.Program) (stmt : Schema.Stmt) (resources : Resources := {}) :
    Option Plan := do
  let .Call dst (.Fn id) args ghosts := stmt.kind | none
  let target ← p.fns[id]?
  guard (ghosts.length == (target.params.filter fun m => m.mode == .Ghost).length)
  decode target id args dst { resources with types := p.types }

variable {f : Schema.Func} {r : Resources} {params : List Schema.Param}
  {args : List Schema.Arg} {xs : List Part} {id : Nat} {dst : Option Nat} {p : Plan}

private theorem part_formal {m : Schema.Param} {arg : Schema.Arg} {q : Part}
    (h : part f r m arg = some q) : q.formal = m.localId := by
  obtain ⟨p,_,eq⟩ := Option.map_eq_some_iff.mp h
  exact eq ▸ p.property

private theorem parts_spec (ok : parts f r params args = some xs) :
    args.length = params.length ∧ xs.map Part.formal = params.map Schema.Param.localId ∧
    ∀ (i : Nat) m a, params[i]? = some m → args[i]? = some a →
      ∃ q, xs[i]? = some q ∧ part f r m a = some q := by
  induction params generalizing args xs with
  | nil =>
    cases args <;> try contradiction
    cases ok
    simp
  | cons m ms ih =>
    cases args with
    | nil => contradiction
    | cons a as =>
      obtain ⟨q,one,h⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨tail,rest,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨len,ids,each⟩ := ih rest
      refine ⟨by simp [len],by simp [part_formal one,ids],?_⟩
      rintro (_ | i) n b hn hb
      · cases hn
        cases hb
        exact ⟨_,rfl,one⟩
      · exact each i n b hn hb

theorem decoded (ok : decode f id args dst r = some p) :
    args.length = (active f).length ∧
    ∃ xs, p = splitArgs id dst xs ∧ xs.map Part.formal = (active f).map Schema.Param.localId ∧
      ∀ (i : Nat) m a, (active f)[i]? = some m → args[i]? = some a →
        ∃ q, xs[i]? = some q ∧ part f r m a = some q := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,seen,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have spec := parts_spec seen
  exact ⟨spec.1,_,rfl,spec.2⟩

theorem split_loan {l : Loan} :
    l ∈ (splitArgs id dst xs).loans ↔ Part.ref l ∈ xs := by
  rw [splitArgs,List.mem_filterMap]
  constructor
  · rintro ⟨q,h,m⟩
    cases q <;> cases m
    exact h
  exact fun h => ⟨_,h,rfl⟩

theorem split_value {n : Nat} {o : Operand} :
    (n,o) ∈ (splitArgs id dst xs).values ↔ Part.val n o ∈ xs := by
  rw [splitArgs,List.mem_filterMap]
  constructor
  · rintro ⟨q,h,m⟩
    cases q <;> cases m
    exact h
  exact fun h => ⟨_,h,rfl⟩

end Makoto.S1.Mixed
