import WindowsPreludeRun
import WindowsPreludeTyped

/-! Check the ordinary packet, recover both original return sites
    and regenerate the scheduler script with the exact tape that
    takes the parent from the entry to its spawn. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Invocation (Request Report Denial Final verifyTable questions ordinaryChecked originalRows)

def translate (k : Nat) (bs : List UInt8) (q : Request) : Option (Tape × Report) := do
  let (_,_,t) ← verifyTable bs
  let (p,i,early,r,no) ← execute k bs q
  let gs ← questions p i no.caller q.args r.parent
  let hs ← questions p i no.caller q.args no.out
  let zs ← Draws.verify bs q.depth q.budget q.codes q.fuel (script k early r no)
  guard (zs.all (observed k early r no))
  return (early,⟨p,i,t,r,no,gs,hs,zs⟩)

structure GeneratedAt (k : Nat) (bs : List UInt8) (q : Request) (early : Tape) (a : Report) : Prop where
  table : verifyTable bs = some (a.core,a.entry,a.table)
  ran : execute k bs q = some (a.core,a.entry,early,a.yes,a.no)
  granted : questions a.core a.entry a.no.caller q.args a.yes.parent = some a.grant
  refused : questions a.core a.entry a.no.caller q.args a.no.out = some a.refusal
  scan : Registry.check bs q.depth a.entry = some a.core
  cover : Draws.Covers a.core a.entry q.budget q.codes q.fuel (script k early a.yes a.no) a.leaves
  observedAll : a.leaves.all (observed k early a.yes a.no) = true

variable {k : Nat} {bs : List UInt8} {q : Request} {early : Tape} {a : Report}

theorem reconstructed (ok : translate k bs q = some (early,a)) : GeneratedAt k bs q early a := by
  simp only [translate,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨u,j,t,side,p,i,early,r,no,ran,gs,first,hs,second,zs,tree,_,all,rfl,rfl⟩ := ok
  obtain ⟨rep,root,_⟩ := evaluated ran
  obtain ⟨base,index,_⟩ := ordinaryChecked side
  obtain ⟨w,other,unique,head,scan,cover⟩ := Draws.universal tree
  have a := (rep u).mp ((base u).mpr rfl)
  have b := (rep w).mp ((unique w).mpr rfl)
  subst u w
  cases Option.some.inj (root.symm.trans index)
  cases Option.some.inj (root.symm.trans head)
  exact ⟨side,ran,first,second,scan,cover,all⟩

#print axioms reconstructed
end Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
