import HostHeapDelegatedEntry

/-! Every body is classified. A body with no standalone proof needs
    a real incoming call from a checked public, main or test function.
    Only private recipients may use the caller's continuation. -/
namespace Makoto.S1.HostReserve.Shared.Delegated
open Schema Raw Full Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192


def accepts (interfaces : List Interface) (p : Schema.Program) (n : Nat) :=
  Bridge.declarations p && GateRaw.Drive.bodyless p &&
  (List.range p.fns.length).all fun i => (p.fns[i]?).any fun f =>
    f.body.isNone || standalone interfaces p n f || (!exposed p i f && linked interfaces p i)

def verify (interfaces : List Interface) (bytes : List UInt8) (n : Nat) :
    Option Schema.Program := do
  let p ← decodeAll bytes
  guard (accepts interfaces p n)
  return p

def Attached [Raw.Full.Goal.Meaning] (interfaces : List Interface) (p : Schema.Program)
    (next i : Nat) (g : Func) : Prop :=
  exposed p i g = false ∧
  ∃ fid f a r count stmt src slots body,
    p.fns[fid]? = some f ∧ exposed p fid f = true ∧
    choose interfaces p f = some (a,r,count) ∧ f.body = some r.code ∧
    Entry interfaces p next fid f ∧ stmt ∈ r.arm ∧
    Handoff.send p f a slots i src = some body ∧ Transfers p f a stmt i src slots body ∧
    g.params = [⟨0,.Value⟩] ∧ typedAt g 0 (.Shared a.ty) = true ∧
    ∃ code site loc, g.body = some (code ++ [⟨.Return none,site,loc⟩]) ∧
      Alias.scan p g a [0] code = true ∧ body = code.length+1

def Covered [Raw.Full.Goal.Meaning] (interfaces : List Interface) (p : Schema.Program) (next : Nat) :=
  ∀ i (f : Func) (code : Block), p.fns[i]? = some f → f.body = some code →
    Entry interfaces p next i f ∨ Attached interfaces p next i f

def Public [Raw.Full.Goal.Meaning] (interfaces : List Interface) (p : Schema.Program) (next : Nat) :=
  ∀ i (f : Func) (code : Block), p.fns[i]? = some f → f.body = some code →
    exposed p i f = true → Entry interfaces p next i f

variable [Raw.Full.Goal.Meaning] {p : Schema.Program} {f : Func} {n i : Nat} {code : Block}
    {interfaces : List Interface} {bytes : List UInt8}

omit [Raw.Full.Goal.Meaning] in
theorem classify (checked : accepts interfaces p n = true)
    (idx : p.fns[i]? = some f) (fn : f.body = some code) :
    standalone interfaces p n f = true ∨
      (exposed p i f = false ∧ linked interfaces p i = true) := by
  have all := (Bool.and_eq_true_iff.mp checked).2
  have lt := (List.getElem?_eq_some_iff.mp idx).choose
  have ok := List.all_eq_true.mp all i (List.mem_range.mpr lt)
  simpa only [idx,Option.any_some,fn,Option.isNone_some,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,Bool.not_eq_true'] using ok

theorem external (read : Raw.decodeAll bytes = some p)
    (checked : accepts interfaces p n = true) (next : Nat) : Public interfaces p next := by
  have ⟨decl,hosts⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1
  intro i f code idx fn visible
  rcases classify checked idx fn with stand|⟨hidden,_⟩
  · exact individual read decl hosts idx fn stand next
  · rw [visible] at hidden
    contradiction

theorem coverage (read : Raw.decodeAll bytes = some p)
    (checked : accepts interfaces p n = true) (next : Nat) : Covered interfaces p next := by
  have ⟨decl,hosts⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1
  intro i g code idx fn
  rcases classify checked idx fn with stand|⟨hidden,link⟩
  · exact .inl (individual read decl hosts idx fn stand next)
  right
  simp only [linked,List.any_eq_true,Option.any_eq_true,Bool.and_eq_true,
    Prod.exists,beq_iff_eq] at link
  obtain ⟨fid,_,f,atF,visible,a,r,count,route,stmt,mem,callee,src,op,eq⟩ := link
  subst callee
  have actual := chosen route
  have shape := (Handoff.selected actual).fn
  obtain ⟨slots,body,edge,resume⟩ := transfer actual mem op
  obtain ⟨_,_,target,ops,site,loc,atG,_,params,ty,_,exec,block,len⟩ := Handoff.recipient edge
  rw [idx] at atG
  cases atG
  exact ⟨hidden,fid,f,a,r,count,stmt,src,slots,body,atF,visible,route,shape,
    external read checked next fid f r.code atF shape visible,mem,edge,resume,params,ty,
    ops,site,loc,exec,block,len⟩

theorem fromBytes (ok : verify interfaces bytes n = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
      ∀ next, Covered interfaces p next ∧ Public interfaces p next := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,read,_,checked,rfl⟩ := ok
  exact ⟨Raw.uniqueAt read,fun next => ⟨coverage read checked next,external read checked next⟩⟩

#print axioms classify
#print axioms external
#print axioms coverage
#print axioms fromBytes
end Makoto.S1.HostReserve.Shared.Delegated
