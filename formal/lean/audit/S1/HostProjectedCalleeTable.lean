import HostProjectedCalleeCorrect

/-! The caller cannot choose a smaller body table. Every executable
    declaration gets its own generated rows and verification bound. -/
namespace Makoto.S1.HostReserve.Projected.Callee
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {env nextEnv : Lengths.Origin} {stack : Spine Window}

variable {bytes : List UInt8} {syntaxDepth : Nat} {paths : List Post.Path}

def packet (bytes : List UInt8) (p : Schema.Program) (depth n syntaxDepth fid : Nat) :
    Option (Func × Nat × List Post.Path) := do
  let (_,f,_,r,paths) ← emit bytes fid (Post.bodies p) depth n
  guard (Post.accepts f syntaxDepth paths)
  return (f,r,paths)

def verify (bytes : List UInt8) (depth n syntaxDepth : Nat) : Option Schema.Program := do
  let p ← Raw.decodeAll bytes
  let all := Post.bodies p
  guard (!all.isEmpty && all.all fun i => (packet bytes p depth n syntaxDepth i).isSome)
  return p

theorem certified (read : Raw.decodeAll bytes = some p)
    (ok : packet bytes p depth n syntaxDepth fid = some (f,r,paths)) :
    p.fns[fid]? = some f ∧
      (∃ code, f.body = some code ∧
        emit bytes fid (Post.bodies p) depth n = some (p,f,code,r,paths)) ∧
      ∀ [Goal.Meaning], Post.AllGoals p f paths ∧ Post.Correct bytes p f fid r := by
  simp only [packet,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨q,_,code,_,_,made,_,checked,rfl,rfl,rfl⟩ := ok
  obtain ⟨_,got,idx,body,_⟩ := emitted made
  cases got.symm.trans read
  exact ⟨idx,⟨code,body,made⟩,fun [_] => ⟨Post.valid checked,correct made (Post.valid checked)⟩⟩

theorem package (ok : verify bytes depth n syntaxDepth = some p) :
    Raw.decodeAll bytes = some p ∧ (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    (Post.bodies p).isEmpty = false ∧
    ∀ i f code, p.fns[i]? = some f → f.body = some code →
      ∃ r paths, packet bytes p depth n syntaxDepth i = some (f,r,paths) ∧
        ∀ [Goal.Meaning], Post.AllGoals p f paths ∧ Post.Correct bytes p f i r := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,read,_,⟨nonempty,checked⟩,rfl⟩ := ok
  refine ⟨read,Raw.uniqueAt read,by simpa using nonempty,?_⟩
  intro i f code idx body
  obtain ⟨⟨g,r,paths⟩,hit⟩ := Option.isSome_iff_exists.mp
    (List.all_eq_true.mp checked i (Post.selected idx body))
  obtain ⟨fn,_,all⟩ := certified read hit
  cases fn.symm.trans idx
  exact ⟨r,paths,hit,all⟩

#print axioms certified
#print axioms package
end Makoto.S1.HostReserve.Projected.Callee
