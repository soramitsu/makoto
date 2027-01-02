import WindowsPrefixWords
import WindowsPrefixReturn

/-! Reconstruct the return terms, task scripts and both outcomes on
    every stream agreeing up to the last read. The stream change need
    not preserve the saved input or history inside an answer. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Domain Invocation

def within (k : Plan) (q : Request) (width : Nat) (xs : Tuple) (a : Report) :=
  (count k.core k.entry q.budget xs q.input a.yes a.no).any (· ≤ width)

def sample (k : Plan) (q : Request) (width : Nat) (validate : Bool) (xs : Tuple) :
    Option Domain.Evidence := do
  let a ← row k q xs
  guard (within k q width xs a)
  guard (!validate || Invocation.accepts {q with args := xs} a)
  return ⟨xs,a.grant,a.refusal⟩

variable {q : Request} {k : Plan} {xs : Tuple} {width : Nat}
    {e : Domain.Evidence} {a : Report} {i : Calls.Oracle}

theorem rowInput (ok : row k q xs = some a)
    (bound : within k q width xs a = true) (same : Agree width q.input i) :
    ∃ u, row k {q with input := i} xs = some u ∧ u.grant = a.grant ∧ u.refusal = a.refusal ∧
      Invocation.accepts {q with args := xs, input := i} u =
      Invocation.accepts {q with args := xs} a := by
  simp only [row,assemble,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists] at ok
  obtain ⟨p,f,r,no,ran,gs,first,hs,second,zs,tree,_,all,rfl⟩ := ok
  simp only [within,Option.any_eq_true,decide_eq_true_eq] at bound
  obtain ⟨n,used,le⟩ := bound
  obtain ⟨a,c,d,h,j,l,more⟩ := continuationsInput ran used (same.mono le)
  refine ⟨⟨p,f,k.table,⟨replace r.worker a h, replace r.parent c j⟩,
    {no with
      before := {no.before with input := i}
      capture := Stdin.transferInput no.capture i
      out := replace no.out d l},gs,hs,zs⟩,?_,rfl,rfl,rfl⟩
  simp only [row,assemble,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists]
  exact ⟨p,f,_,_,more,gs,first,hs,second,zs,tree,(),all,rfl⟩

theorem sampled {validate : Bool} :
    sample k q width validate xs = some e ↔
    ∃ u, row k q xs = some u ∧ within k q width xs u = true ∧
      (!validate || Invocation.accepts {q with args := xs} u) = true ∧
      e = ⟨xs,u.grant,u.refusal⟩ := by
  simp only [sample,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨u,ok,_,fit,_,pass,rfl⟩
    exact ⟨u,ok,fit,pass,rfl⟩
  rintro ⟨u,ok,fit,pass,rfl⟩
  exact ⟨u,ok,(),fit,(),pass,rfl⟩

theorem sampleIff :
    sample k q width true xs = some e ↔
      sample k q width false xs = some e ∧ checkOne k q xs = true := by
  simp only [sampled,checkOne]
  cases row k q xs <;> simp [and_assoc,and_comm]

theorem sampleInput (ok : sample k q width true xs = some e)
    (same : Agree width q.input i) :
    collect k {q with input := i} true xs = some e := by
  obtain ⟨u,rowAt,fit,pass,rfl⟩ := sampled.mp ok
  obtain ⟨v,again,g,r,h⟩ := rowInput rowAt fit same
  simp only [collect,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq]
  exact ⟨v,again,(),by rw [h]; exact pass,by rw [g,r]⟩

#print axioms rowInput
#print axioms sampled
#print axioms sampleIff
#print axioms sampleInput
end Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
