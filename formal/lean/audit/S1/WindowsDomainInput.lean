import WindowsDomainAll
import WindowsStdinReturn

/-! For a Core with no byte reader, the same generated obligations and
    the same complete scheduler tree apply to every input oracle. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Domain
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Invocation Stdin

def onInput (a : Report) (i : Calls.Oracle) : Report :=
  {a with yes := resultInput a.yes i, no := receiptInput a.no i}

variable {bs : List UInt8} {q : Request} {limit : Nat} {k : Plan} {xs : Tuple} {a : Report}

theorem rowInput (shut : quiet k.core = true) (ok : row k q xs = some a) (i : Calls.Oracle) :
    row k {q with input := i} xs = some (onInput a i) := by
  simp only [row,assemble,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists] at ok ⊢
  obtain ⟨p,j,r,no,ran,gs,first,hs,second,zs,tree,_,all,rfl⟩ := ok
  exact ⟨p,j,resultInput r i,receiptInput no i,continuationsInput shut ran i,
    gs,first,hs,second,zs,tree,(),all,rfl⟩

theorem oneInput (shut : quiet k.core = true) (ok : checkOne k q xs = true) (i : Calls.Oracle) :
    checkOne k {q with input := i} xs = true := by
  unfold checkOne at ok ⊢
  cases r : row k q xs with
  | none => simp [r] at ok
  | some a =>
    rw [r] at ok
    rw [rowInput shut r i]
    exact ok

theorem checkInput (shut : quiet k.core = true) (i : Calls.Oracle) :
    check bs {q with input := i} limit = some k ↔ check bs q limit = some k := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,List.all_eq_true]
  constructor
  · rintro ⟨k,built,_,all,rfl⟩
    exact ⟨k,built,(),fun xs mem => oneInput shut (all xs mem) q.input,rfl⟩
  rintro ⟨k,built,_,all,rfl⟩
  exact ⟨k,built,(),fun xs mem => oneInput shut (all xs mem) i,rfl⟩

#print axioms rowInput
#print axioms oneInput
#print axioms checkInput
end Makoto.S1.Cooperative.Network.Typed.Fork.Domain
