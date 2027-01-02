import WindowsPausesRun
import WindowsPausesTyped

/-! Check the ordinary packet, recover both original return sites
    and explore the two typed continuations. The yield count selects
    a traversal. The traversal checks every instruction it consumes. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Raw.Full.Goal
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi

open Invocation (Request Report Denial Final verifyTable questions ordinaryChecked originalRows)

def assemble (k : Nat) (q : Request) (t : Packet) (run : Option (Schema.Program × Nat × JoinResults × Denial))
    (explore : Draws.Inputs Raw.Full.Value → Option (List Final)) : Option Report := do
  let (p,i,r,no) ← run
  let gs ← questions p i no.caller q.args r.parent
  let hs ← questions p i no.caller q.args no.out
  let zs ← explore (script k r no)
  guard (zs.all (observed k r no))
  return ⟨p,i,t,r,no,gs,hs,zs⟩

def translate (k : Nat) (bs : List UInt8) (q : Request) : Option Report := do
  let (_,_,t) ← verifyTable bs
  assemble k q t (execute k bs q)
    (Draws.verify bs q.depth q.budget q.codes q.fuel)

structure GeneratedAt (k : Nat) (bs : List UInt8) (q : Request) (a : Report) : Prop where
  table : verifyTable bs = some (a.core,a.entry,a.table)
  ran : execute k bs q = some (a.core,a.entry,a.yes,a.no)
  granted : questions a.core a.entry a.no.caller q.args a.yes.parent = some a.grant
  refused : questions a.core a.entry a.no.caller q.args a.no.out = some a.refusal
  scan : Registry.check bs q.depth a.entry = some a.core
  cover : Draws.Covers a.core a.entry q.budget q.codes q.fuel (script k a.yes a.no) a.leaves
  observedAll : a.leaves.all (observed k a.yes a.no) = true

variable {k : Nat} {bs : List UInt8} {q : Request} {a : Report}

theorem reconstructed (ok : translate k bs q = some a) : GeneratedAt k bs q a := by
  simp only [translate,assemble,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists] at ok
  obtain ⟨u,j,t,side,p,i,r,no,ran,gs,first,hs,second,zs,tree,_,all,rfl⟩ := ok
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
end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
