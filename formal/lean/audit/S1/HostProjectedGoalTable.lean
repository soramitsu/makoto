import HostProjectedGoalCheck
import HostProjectedGoalCorrect

/-! Traverse every executable declaration, with the body table
    derived from the decoded input. A shorter user list cannot hide a
    failing postcondition. -/
namespace Makoto.S1.HostReserve.Projected.Post
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {src env : Lengths.Origin}

variable {bytes : List UInt8} {code : Block} {paths : List Path} {syntaxDepth : Nat}

def bodies (p : Schema.Program) : List Nat :=
  (List.range p.fns.length).filter fun i => (p.fns[i]?).any fun f => f.body.isSome

def checked (bytes : List UInt8) (ids : List Nat) (depth n syntaxDepth fid : Nat) : Bool :=
  (emit bytes fid ids depth n).any fun (_,f,_,_,paths) => accepts f syntaxDepth paths

def verify (bytes : List UInt8) (depth n syntaxDepth : Nat) : Option Schema.Program := do
  let p ← Raw.decodeAll bytes
  let ids := bodies p
  guard (!ids.isEmpty && ids.all (checked bytes ids depth n syntaxDepth))
  return p

theorem selected (idx : p.fns[fid]? = some f) (body : f.body = some code) : fid ∈ bodies p := by
  have lt := (List.getElem?_eq_some_iff.mp idx).choose
  exact List.mem_filter.mpr ⟨List.mem_range.mpr lt,by simp [idx,body]⟩

theorem original (made : emit bytes fid ids depth n = some (p,f,code,r,paths)) :
    Raw.decodeAll bytes = some p ∧ p.fns[fid]? = some f ∧ f.body = some code := by
  have pass := (emitted made).1
  simp only [Lengths.verify,Controls.measure,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at pass
  obtain ⟨_,_,_,_,⟨_,read,_,_,_,idx,_,body,_,_,_,_,rfl,rfl,rfl,rfl⟩,
    _,_,_,_,rfl,rfl,rfl,rfl⟩ := pass
  exact ⟨read,idx,body⟩

theorem package (ok : verify bytes depth n syntaxDepth = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧ (bodies p).isEmpty = false ∧
    ∀ i f code, p.fns[i]? = some f → f.body = some code →
      ∃ r paths, emit bytes i (bodies p) depth n = some (p,f,code,r,paths) ∧
        ∀ [Goal.Meaning], AllGoals p f paths ∧ Correct bytes p f i r := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,read,_,⟨nonempty,all⟩,rfl⟩ := ok
  refine ⟨Raw.uniqueAt read,by simpa using nonempty,?_⟩
  intro i f code idx body
  have done := List.all_eq_true.mp all i (selected idx body)
  simp only [checked,Option.any_eq_true,Prod.exists] at done
  obtain ⟨q,g,source,r,paths,made,pass⟩ := done
  obtain ⟨bytesEq,atEntry,real⟩ := original made
  cases bytesEq.symm.trans read
  cases atEntry.symm.trans idx
  cases real.symm.trans body
  exact ⟨r,paths,made,fun [_] => ⟨valid pass,correct made (valid pass)⟩⟩

#print axioms selected
#print axioms original
#print axioms package
end Makoto.S1.HostReserve.Projected.Post
