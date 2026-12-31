import HostHeapLayerScan

/-! Check an entire direct-call tree. Each function uses the same
    loop grammar. A cyclic call cannot be justified merely by reaching
    the search limit. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Layer
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def bodyCost (p : Schema.Program) (children : CallsTo) (patience depth : Nat) (f : Func) :
    Option Bound := do
  guard (Calls.declared p f)
  let code ← f.body
  let last ← code.getLast?
  let (u,a) ← scan p f children patience depth (Static.begin f) code.dropLast
  guard (Across.exit p f u last.kind)
  return a

def check (p : Schema.Program) (patience depth : Nat) : Nat → CallsTo
  | 0 => fun _ => none
  | d+1 => bodyCost p (check p patience depth d) patience depth

variable {obs : Obs} {p : Schema.Program} {f : Func} {req : HostBox.Request obs}
    {direct patience depth n : Nat} {a : Bound} {u : Static.St} {c : Config Window}
    {s : Memory obs} {store : Store}
    {children : CallsTo}

theorem body (valid : Issued obs p children)
    (ok : bodyCost p children patience depth f = some a) : Function obs p f a := by
  simp only [bodyCost,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,decl,full,found,⟨op,i,sp⟩,last,u,_,pass,_,exit,rfl⟩ := ok
  obtain ⟨code,rfl⟩ := List.getLast?_eq_some_iff.mp last
  rw [List.dropLast_concat] at pass
  change Across.exit p f u op = true at exit
  cases op <;> try contradiction
  refine ⟨decl,code,_,i,sp,u,found,?_,exit⟩
  intro child program owner
  subst p f
  exact scanned child valid patience depth pass

theorem checked (obs : Obs) (p : Schema.Program) (patience depth direct : Nat) :
    Issued obs p (check p patience depth direct) := by
  induction direct with
  | zero => intro g a ok;contradiction
  | succ d ih =>
    intro g a ok
    exact body ih ok

#print axioms body
#print axioms checked
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Layer
