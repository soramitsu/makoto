import OpenCoreCoverage
import OpenCoreProgram

namespace Makoto.S1.CoreVC.Native.OpenCore
open Bridge
open Machine (Config Label step Prefix Finishes Safe)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
/- Supply the induction base from the ordinary unmonitored Core
derivation. The only input is coverage of every procedure and entry.
No execution bound is part of a user's precondition. -/

variable {p : Schema.Program} {i : Nat} {args : List Int} {c : Config}

theorem establish (coverage : Coverage p) (pre : Begins p i args c) :
    Ready p i args c := by
  cases pre with
  | @main f raw empty main pos code _ =>
    obtain ⟨_,j,g,stmts,t,events,entry,atIndex,source,_,typed,valid,run⟩ := coverage
    cases Option.some.inj (main.symm.trans entry)
    cases Option.some.inj (pos.symm.trans atIndex)
    cases Option.some.inj (code.symm.trans source)
    have evaluation := (run t events).mpr ⟨rfl,rfl⟩
    obtain ⟨n,finish⟩ := Machine.resume evaluation valid [] ⟨0,.halted⟩
    refine ⟨t,n,finish,rfl,rfl,?_⟩
    rw [result,if_pos main]
    exact ⟨empty,main,_,pos,typed⟩
  | @procedure f b lower other pos read adm =>
    obtain ⟨t,x,events,answer,valid,run⟩ :=
      privateRun coverage.1 lower other pos read adm
    have evaluation := (run t events).mpr ⟨rfl,rfl⟩
    obtain ⟨n,finish⟩ := Machine.resume evaluation valid [] ⟨0,.halted⟩
    refine ⟨t,n,finish,rfl,rfl,?_⟩
    have value : result p i ⟨[],t⟩ = some x := by
      simp only [result,if_neg other,pos,read,bind,Option.bind,answer.1]
    rw [value]
    exact ⟨lower,other,_,_,pos,read,adm,answer⟩

theorem generated (coverage : Coverage p) (xs : List Int) :
    AllGoals (translate p xs) :=
  fun _ _ pre => preserve (establish coverage pre)

theorem correct (coverage : Coverage p) (xs : List Int) :
    Makoto.S1.Correct (translate p xs) := Makoto.S1.sound (generated coverage xs)

theorem mainExists (coverage : Coverage p) :
    ∃ i f raw, p.entry = some i ∧ p.fns[i]? = some f ∧ f.body = some raw ∧
      Begins p i [] (start f raw.dropLast []) := by
  obtain ⟨_,i,f,raw,_,_,entry,pos,code,unit,_⟩ := coverage
  exact ⟨i,f,raw,entry,pos,code,.main rfl entry pos code unit⟩

#print axioms establish
#print axioms generated
#print axioms correct
#print axioms mainExists
end Makoto.S1.CoreVC.Native.OpenCore
