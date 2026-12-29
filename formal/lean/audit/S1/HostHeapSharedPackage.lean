import HostHeapSharedEntry

/-! Use VC.Package.covers with a separate checked route for shared
    wrappers. The ordinary route retains the original mixed engine and
    its source postconditions. Calls between routes are not accepted. -/
namespace Makoto.S1.HostReserve.Shared
open Schema Raw Full Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

open StaticBox.Across

def lookup (interfaces : List Interface) (p : Schema.Program) (f : Func) :=
  interfaces.find? fun a => (select p f a).isSome

def test (interfaces : List Interface) : VC.Package.TestEntry :=
  fun p q obs limit post =>
    match p.fns[q.fid]?.bind (lookup interfaces p) with
    | some a => wrapped a p q limit post
    | none => VC.Bound.verified p q obs limit post

def accepts (interfaces : List Interface) (p : Schema.Program) (n : Nat) : Bool :=
  Bridge.declarations p && GateRaw.Drive.bodyless p &&
    p.fns.all fun f => f.body.isNone ||
      match lookup interfaces p f with
      | some _ => f.ensures.isEmpty
      | none => f.ensures.all (sameLength f) && (StaticBox.Across.measure p f n).isSome

def verify (interfaces : List Interface) (bytes : List UInt8) (n : Nat) :
    Option Schema.Program := do
  let p ← decodeAll bytes
  guard (accepts interfaces p n)
  return p

variable [Raw.Full.Goal.Meaning] {p : Schema.Program} {n : Nat}
    {bytes : List UInt8} {interfaces : List Interface}

theorem coverage (read : Raw.decodeAll bytes = some p)
    (checked : accepts interfaces p n = true) (next : Nat) :
    VC.Package.covers (test interfaces) p next := by
  simp only [accepts,Bool.and_eq_true] at checked
  obtain ⟨⟨decl,hosts⟩,all⟩ := checked
  intro i f code idx fn args good _ input
  have rule := List.all_eq_true.mp all f (List.mem_of_getElem? idx)
  simp only [fn,Option.isNone_some,Bool.false_or] at rule
  simp only [test,idx,Option.bind_some]
  cases chosen : lookup interfaces p f with
  | some a =>
    rw [chosen] at rule
    have claims : f.ensures = [] := List.isEmpty_iff.mp rule
    unfold lookup at chosen
    have found := List.find?_some chosen
    obtain ⟨r,selectOk⟩ := Option.isSome_iff_exists.mp found
    constructor
    · intro b pos obs world
      exact verified selectOk idx good claims pos (by intro h; contradiction)
    · intro _
      exact ⟨1,3,fun _ pos _ time _ _ => verified selectOk idx good claims pos (fun _ => time)⟩
  | none =>
    simp only [chosen,Bool.and_eq_true,Option.isSome_iff_exists] at rule
    obtain ⟨post,cost,measured⟩ := rule
    let atCost := fun w => (⟨i,args,⟨cost.ticks,cost.depth⟩,0,next,w,input⟩ : VC.Input)
    have rectangle (obs : HostBox.Obs) (world : Effects.World) (b : Budget) (pos : 0 < b.depth) :=
      VC.Depth.rectangle (a := atCost world) (obs := obs)
        (post := VC.Package.promises args) decl hosts (VC.Depth.promises args)
        (generate read idx fn measured good (.inr post) (Nat.le_refl _) (Nat.le_refl _)) b pos
    exact ⟨fun b pos obs w => (rectangle obs w b pos).1,fun _ =>
      ⟨cost.depth,cost.ticks,fun b pos d t obs w => (rectangle obs w b pos).2 d t⟩⟩

theorem fromBytes (ok : verify interfaces bytes n = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧ ∀ next, VC.Package.covers (test interfaces) p next := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,read,_,checked,rfl⟩ := ok
  exact ⟨Raw.uniqueAt read,coverage read checked⟩

#print axioms coverage
#print axioms fromBytes

end Makoto.S1.HostReserve.Shared
