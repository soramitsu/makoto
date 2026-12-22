import BorrowProgram
import Schema

/-! Read every function body. Unsupported ordinary functions invalidate
the table. Intrinsics have no executable projections. -/
namespace Makoto.S1.Loans.Nested.Borrow
open Windows
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def positive : Schema.Clause → Option Nat
  | ⟨⟨.Binary .Gt
      ⟨.SeqLen ⟨.View ⟨.Local i, .Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩,.MathInt,_⟩
      ⟨.Int "0",.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩ => some i
  | _ => none

def formal (param : Schema.Param) : Option Loan :=
  let i := param.localId
  match param.mode with
  | .Ref => some ⟨i,⟨i,[]⟩,false,false⟩
  | .RefMut => some ⟨i,⟨i,[]⟩,true,false⟩
  | _ => none

def mutable (f : Schema.Func) (i : Nat) : Bool :=
  f.params.any (fun m => m.localId == i && m.mode == .RefMut) ||
    (f.locals[i]?.any (·.isMutable) && !f.params.any (fun m => m.localId == i && m.mode == .Ref))

def scalar : Option Schema.Ty → Bool
  | some .Unit | some .Bool | some (.Int _) => true
  | _ => false

def copyOK (f : Schema.Func) : Operand → Bool
  | .copy i => scalar (localTy f.locals i)
  | _ => true

def localOK (types : Table) (f : Schema.Func) : Local → Bool
  | .bind _ (.load p) => scalar (project types f.locals p)
  | .assign p o => mutable f p.root && copyOK f o
  | .bounds _ o _ => copyOK f o
  | .range _ lo hi _ _ => copyOK f lo && copyOK f hi
  | _ => false

def slot (ty : Schema.Ty) : Schema.LocalDecl :=
  ⟨.Temp 0,ty,false,false,⟨0,0,0⟩⟩

theorem slotTypes (xs : Slots) (i : Nat) :
    localTy ((xs.map Schema.LocalDecl.ty).map slot) i = localTy xs i := by
  simp [localTy,List.getElem?_map,Option.map_map,Function.comp_def,slot]

def split (p : Schema.Program) (rev : List Schema.Stmt) :
    Option (Regions.Core.Locals × Option (Nat × Mixed.Plan)) := do
  match rev with
  | (stmt@⟨.Call none _ _ [],_,_⟩) :: rest =>
    return (← Regions.Core.localsOnly rest.reverse,some (stmt.site,← Mixed.atCall p stmt))
  | _ => return (← Regions.Core.localsOnly rev.reverse,none)

def extract (p : Schema.Program) (f : Schema.Func) : Option (Option Proc) := do
  if f.intrinsic.isSome then
    guard f.body.isNone
    return none
  guard (!f.mayDiverge && f.effects.isEmpty && f.ensures.isEmpty && f.decreases.isEmpty &&
    f.contractCases.isEmpty && f.traitContract.isNone && f.locals.all (fun l => !l.ghost))
  let .Unit := f.ret | none
  let body ← f.body
  let ⟨.Return none,_,_⟩ :: rev := body.reverse | none
  let ids := f.params.map (·.localId)
  guard (decide ids.Nodup && f.params.all fun m => m.localId < f.locals.length && m.mode != .Ghost)
  let needed ← f.requires.mapM positive
  guard (needed.all fun i => ids.contains i &&
    decide (localTy f.locals i = some (.Slice (.Int .U8))))
  let (setup,tail) ← split p rev
  guard (setup.all fun cmd => localOK p.types f cmd.2)
  guard (tail.all fun c =>
    c.2.loans.all (fun l => !l.exclusive || mutable f l.place.root) &&
    c.2.values.all (fun b => copyOK f b.2))
  return some ⟨(f.locals.map Schema.LocalDecl.ty).map slot,f.params.filterMap formal,ids,needed,setup,tail⟩

structure Graph where
  types : Table
  procedures : List (Option Proc)
  entry : Option Nat

def graph (p : Schema.Program) : Option Graph := do
  let procs ← p.fns.mapM (extract p)
  guard (p.entry.all fun id => (procs[id]?.join).isSome)
  return ⟨p.types,procs,p.entry⟩

def Graph.world (g : Graph) (rank : Nat → Nat) : World where
  types := g.types
  lookup i := g.procedures[i]?.join
  rank := rank

def Covers (d : World) :=
  ∀ i f, d.lookup i = some f → ∀ s, Starts d f s → pass d (d.rank i+1) i s = true

def strict (d : World) : Environment where
  lookup i := match d.lookup i with
    | none => missing
    | some f => {function d i f with pre := fun u => ∃ s, u = some s ∧ Starts d f s}
  order := (program d).order

theorem discharged {d : World} (covers : Covers d) : strict d = program d := by
  have eq : (strict d).lookup = (program d).lookup := by
    funext i
    cases lookup : d.lookup i with
    | none => simp [strict,program,lookup]
    | some f =>
      have same : (fun u => ∃ s, u = some s ∧ Starts d f s) = (function d i f).pre := by
        funext u
        apply propext
        constructor
        · rintro ⟨s,rfl,start⟩
          exact ⟨s,rfl,start,_,covers i f lookup s start⟩
        · rintro ⟨s,rfl,start,_⟩
          exact ⟨s,rfl,start⟩
      rw [linked lookup]
      simp only [strict,lookup]
      rw [same]
  exact congrArg (fun lookup => Program.mk lookup (program d).order) eq

def Entire (d : World) :=
  AllGoals (strict d) ∧ Makoto.S1.Correct (strict d) ∧
    ∀ i f, d.lookup i = some f → ∀ s, Starts d f s → Conclusion (strict d) d i f s

theorem entire {d : World} (covers : Covers d) : Entire d := by
  unfold Entire
  rw [discharged covers]
  exact ⟨allGoals d,correct d,fun i f lookup s start =>
    conclude lookup ⟨start,_,covers i f lookup s start⟩⟩

def Received (raw : CoreBytes.Bytes) (g : Graph) :=
  ∃ p, CoreBytes.Projected raw Schema.decode p ∧ graph p = some g

theorem fromBytes {raw : CoreBytes.Bytes} {g : Graph} {rank : Nat → Nat}
    (read : Received raw g) (covers : Covers (g.world rank)) :
    ∀ p, CoreBytes.Projected raw Schema.decode p →
      ∃ h, graph p = some h ∧ h = g ∧ Entire (h.world rank) := by
  obtain ⟨p,seen,decoded⟩ := read
  intro q observed
  cases seen.unique observed
  exact ⟨_,decoded,rfl,entire covers⟩

end Makoto.S1.Loans.Nested.Borrow
