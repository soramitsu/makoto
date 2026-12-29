import HostCellConstructorSite

/-! A synchronization constructor consumes a moved counter pair or
    reads a literal U64 word. Recover the refinement tag from the
    destination type and check the bodyless callee independently. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {obs : Machine.Obs} {q : Node obs}
    {j : Site} {f g : Func} {i tag : Nat} {v : Raw.Full.Value} {t : Store}

def accepts (p : Schema.Program) (q : Node obs) (f g : Func) (j : Site)
    (v : Raw.Full.Value) : Option (Tasks.Cell Raw.Full.Value) := do
  guard (g.name.modName == "@builtin" && g.requires.isEmpty && v.owners.isEmpty)
  let dest ← f.locals[j.dst]?
  guard (!dest.ghost)
  match dest.ty,j.arg with
  | .Mutex (.Refined tag),.Move i =>
    guard (EchoShared.maker .MutexNew (.Refined tag) dest.ty g &&
      EchoShared.localTypes f [(i,.Refined tag)] && i != j.dst && (q.aux i).isNone &&
      !q.data.host.calls.live.views.contains i && StatsRefinement.accepts p tag v)
    return ⟨.mutex,tag,v⟩
  | .Atomic (.Int .U64),.Const (.Int _ .U64) =>
    guard (EchoShared.maker .AtomicNew (.Int .U64) dest.ty g && f.effects.contains .Thread &&
      fits p false 64 (.Int .U64) v)
    return ⟨.atomic,3,v⟩
  | _,_ => none

def Valid (p : Schema.Program) (cell : Tasks.Cell Raw.Full.Value) : Prop :=
  cell.value.owners = [] ∧ match cell.kind with
  | .mutex => StatsRefinement.Valid p cell.tag cell.value
  | .atomic => cell.tag = 3 ∧ Static.Has p false (.Int .U64) cell.value

structure Payload (p : Schema.Program) (q : Node obs) (f g : Func) (j : Site)
    (v : Raw.Full.Value) (cell : Tasks.Cell Raw.Full.Value) : Prop where
  valid : Valid p cell
  value : cell.value = v
  builtin : g.name.modName = "@builtin"
  pre : g.requires = []
  layout : ∃ dest, f.locals[j.dst]? = some dest ∧ dest.ghost = false ∧
    match cell.kind with
    | .mutex => dest.ty = .Mutex (.Refined cell.tag) ∧
        EchoShared.maker .MutexNew (.Refined cell.tag) dest.ty g = true ∧
        ∃ i, j.arg = .Move i ∧ i ≠ j.dst ∧ (q.aux i) = none ∧
          i ∉ q.data.host.calls.live.views ∧ EchoShared.localTypes f [(i,.Refined cell.tag)] = true
    | .atomic => dest.ty = .Atomic (.Int .U64) ∧
        EchoShared.maker .AtomicNew (.Int .U64) dest.ty g = true ∧ .Thread ∈ f.effects ∧
        ∃ word, j.arg = .Const (.Int word .U64)

variable {cell : Tasks.Cell Raw.Full.Value}

theorem payload (ok : accepts p q f g j v = some cell) : Payload p q f g j v cell := by
  simp only [accepts,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,Bool.not_eq_true'] at ok
  obtain ⟨_,⟨⟨name,pre⟩,free⟩,dest,slot,_,ng,ok⟩ := ok
  split at ok <;> try contradiction
  · rename_i t i ty arg
    simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,
      Option.some.injEq,bne_iff_ne,Option.isNone_iff_eq_none] at ok
    obtain ⟨_,⟨⟨⟨⟨⟨maker,localOK⟩,ne⟩,none⟩,clear⟩,valid⟩,rfl⟩ := ok
    obtain ⟨_,_,inv⟩ := StatsRefinement.accepted_iff.mp valid
    exact ⟨⟨free,inv⟩,rfl,name,pre,dest,slot,ng,ty,maker,i,arg,ne,none,by simpa using clear,localOK⟩
  · rename_i word ty arg
    simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,⟨⟨maker,effect⟩,valid⟩,rfl⟩ := ok
    exact ⟨⟨free,rfl,Static.fitsHas valid⟩,rfl,name,pre,dest,slot,ng,ty,maker,
      by simpa using effect,word,arg⟩

#print axioms payload

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
