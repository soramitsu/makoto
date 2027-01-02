import WindowsPausesBound
import WindowsPausesVerify

/-! Reuse the same decoded entry for all calls. The original prefix
    suffices to preserve both sets of clauses, schedule checks and
    the final decision even when the caller's history changes. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Invocation (Report Request verifyTable ordinaryChecked)

def row (k : Nat) (d : Domain.Plan) (q : Request) : Option Report :=
  let run := atCount k d.core d.entry q.budget q.args q.input q.sizes
  let pair := Invocation.continuations q.budget q.args q.input q.deniedFuel run
  assemble k q d.table pair fun data =>
    Draws.tree Raw.machine d.core q.budget q.codes q.fuel data
      (initial Raw.machine d.core d.entry 0)

variable {k n : Nat} {d : Domain.Plan} {q : Request} {a : Report}
    {bs : List UInt8} {i : Calls.Oracle}

theorem readyRow (ready : Domain.Ready bs q.depth d) :
    row k d q = translate k bs q := by
  obtain ⟨table,scan,_⟩ := ready
  obtain ⟨_,root,_⟩ := ordinaryChecked table
  have dec : Raw.decodeAll bs = some d.core := by
    simp only [verifyTable,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at table
    obtain ⟨_,read,_,_,_,_,_,_,_,_,_,_,rfl,_,_⟩ := table
    exact read
  have eq : Draws.verify bs q.depth q.budget q.codes q.fuel =
      fun data : Draws.Inputs Raw.Full.Value =>
        Draws.tree Raw.machine d.core q.budget q.codes q.fuel data
          (initial Raw.machine d.core d.entry 0) := by
    funext data
    simp only [Draws.verify,dec,root,Option.bind_eq_bind,Option.bind_some,scan]
    rfl
  simp only [row,translate,table,execute,dec,root,Option.bind_eq_bind,Option.bind_some,scan,eq]
  rfl

theorem bound (ok : row k d q = some a) :
    ∃ n, count k d.core d.entry q.budget q.args q.input a.yes a.no = some n ∧
      n ≤ Prefix.limitFor q := by
  simp only [row,assemble,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists] at ok
  obtain ⟨_,_,_,_,ran,_,_,_,_,_,_,_,_,rfl⟩ := ok
  exact readBound ran

theorem rowInput (ok : row k d q = some a)
    (used : count k d.core d.entry q.budget q.args q.input a.yes a.no = some n)
    (same : Prefix.Agree n q.input i) :
    ∃ u, row k d {q with input := i} = some u ∧ u.grant = a.grant ∧ u.refusal = a.refusal ∧
      Invocation.accepts {q with input := i} u = Invocation.accepts q a := by
  simp only [row,assemble,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists] at ok
  obtain ⟨p,f,r,no,ran,gs,first,hs,second,zs,tree,_,all,rfl⟩ := ok
  obtain ⟨a,c,b,h,j,l,more⟩ := continuationsInput ran used same
  refine ⟨⟨p,f,d.table,⟨Prefix.replace r.worker a h,Prefix.replace r.parent c j⟩,
    {no with
      before := {no.before with input := i}
      capture := Stdin.transferInput no.capture i
      out := Prefix.replace no.out b l},gs,hs,zs⟩,?_,rfl,rfl,rfl⟩
  simp only [row,assemble,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists]
  exact ⟨p,f,_,_,more,gs,first,hs,second,zs,tree,(),all,rfl⟩

#print axioms readyRow
#print axioms bound
#print axioms rowInput
end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
