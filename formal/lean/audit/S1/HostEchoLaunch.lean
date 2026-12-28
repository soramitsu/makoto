import HostClosureTransfer
import EchoTerminalCheck

/-! Apply the argument and relay theorems to the two Echo worker bodies.
    Neither projected vector is used to execute a mutex or an atomic
    operation. The closure step keeps the original grant table. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoParent.Launch
open Raw Raw.Full Raw.Full.Goal Raw.Full.ThreadQuestions HostSpawn HostSpawn.Decoded
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

def input (f : Schema.Func) : Sym :=
  let slots := List.replicate f.locals.length (none : Option Term)
  let cur := (slots.set 21 (some (.var (.free 0 (.Int .U64))))).set 27 (some (.var (.free 1 (.Int .I64))))
  let cur := (cur.set 32 (some (.var (.free 2 .Unit)))).set 34 (some (.var (.free 3 .Unit)))
  ⟨[⟨0,.Int .U64,.version 21 0⟩,⟨1,.Int .I64,.version 27 0⟩,
    ⟨2,.Unit,.version 32 0⟩,⟨3,.Unit,.version 34 0⟩],[],cur⟩

def versions (f : Schema.Func) := List.replicate f.locals.length 0

def inspect (p : Schema.Program) : Option (Schema.Func × Out) := do
  guard (EchoShared.check p && EchoClosure.check p)
  let f ← p.fns[10]?
  let out ← ThreadQuestions.spawn p f 4 (versions f) (input f) 35 14 captures
  return (f,out)

variable {p : Schema.Program} {f : Schema.Func} {c : Cells} {s : Store}
    {out : Out} {x y : Int}

def suppliedTo (p : Schema.Program) (g : Schema.Func) (xs : List S1.Value) [Meaning] :=
  Raw.Full.Static.Admissible p (erase p g) (xs.map Decoded.project) ∧
    Requires p (erase p g) (xs.map Decoded.project)

structure Delivered [Meaning] (p : Schema.Program) (f : Schema.Func) (out : Out)
    (c : Cells) (x y : Int) : Prop where
  source : p.fns[10]? = some f
  issued : Decoded.check p f 4 (versions f) (input f) (c.cloned x y) (.Spawn 35 14 captures) =
    some (EchoSpawn.request (c.parent x y) (c.args x y),out)
  relay : ∃ g h args a b, p.fns[14]? = some g ∧ p.fns[7]? = some h ∧
    g.body = some (EchoClosure.callBody args a b) ∧
    Closure.relay (c.worker x y).slots args =
      some ((c.worker x y).slots,EchoClosure.residue x y) ∧
    FixedSlots.Supports (FixedSlots.roots h) (EchoClosure.handles c.mu c.atom) ∧
    Supplied f g captures (c.worker x y) ∧
    suppliedTo p g (EchoShared.values c.mu c.atom x y) ∧
    suppliedTo p h (EchoShared.values c.mu c.atom x y)

theorem delivers [Meaning] (ok : inspect p = some (f,out)) (atFork : Fork p c x y s) :
    Delivered p f out c x y := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,⟨_,relay⟩,_,fn,_,made,eq1,eq2⟩ := ok
  subst f out
  obtain ⟨_,_,_,_,_,_,_,_,stmt,_,_,_,_,_,kind,issued⟩ := atFork.agrees fn made
  rw [kind] at issued
  refine ⟨fn,issued,?_⟩
  obtain ⟨_,prepared,admitted⟩ := Decoded.selected (V := Unit) (F := Unit) issued
  obtain ⟨g,workerAt,zero,_,_,_,params⟩ := Decoded.arguments prepared admitted
  obtain ⟨w,h,args,a,b,wa,ha,link,body,_,handles,send,_⟩ := EchoClosure.forward
    (m := c.mu) (a := c.atom) relay rfl rfl x y
  cases Option.some.inj (wa.symm.trans workerAt)
  let xs := EchoShared.values c.mu c.atom x y
  have slots : ∀ i, (c.worker x y).slots i = xs[i]? := by
    intro i
    match i with
    | 0 | 1 | 2 | 3 | _+4 => rfl
  have first := params.typed (xs := xs) slots rfl p
  refine ⟨_,h,args,a,b,workerAt,ha,body,send,handles,params,⟨first,?_,?_⟩,
    Closure.transfer link first⟩
  · intro i v d t hit _ _
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hit)
    simp [(Decoded.bare u).2.2]
  · simp [ThreadQuestions.zeros] at zero
    simp [ThreadQuestions.erase,zero.1.1.1.1.2]

theorem sample [Meaning] (ok : inspect p = some (f,out)) :
    Delivered p f out Worker.Joint.Single.cells 17 1 := by
  apply delivers (s := Worker.Joint.Single.accepted 11 17) ok
  have shared : EchoShared.check p = true := by
    simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
      Bool.and_eq_true] at ok
    exact ok.choose_spec.1.1
  exact ⟨rfl,rfl,by decide,by decide,by decide,parentReady shared _ (by decide) (by decide)⟩

#print axioms delivers
#print axioms sample
end Makoto.S1.HostLive.StaticFlow.EchoParent.Launch
