import WindowsInvocationRuns
import WindowsInvocationReturn
import WindowsInvocationTable

/-! Reconstruct the ordinary rows and two ordered lists for one
    invocation. The ordinary packet excludes exactly the task entry.
    Translation does not assume that either list of promises holds. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Invocation
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Raw.Full.Goal
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi

structure Request where
  depth : Nat
  budget : Raw.Budget
  args : List Raw.Full.Value
  input : Calls.Oracle
  sizes : Sizes
  codes : Codes Raw.Full.Value
  fuel : Nat
  deniedFuel : Nat

structure Report where
  core : Schema.Program
  entry : Nat
  table : Packet
  yes : JoinResults
  no : Denial
  grant : List Goal.Obligation
  refusal : List Goal.Obligation
  leaves : List Final

def assemble (q : Request) (t : Packet) (run : Option (Schema.Program × Nat × JoinResults × Denial))
    (explore : Draws.Inputs Raw.Full.Value → Option (List Final)) : Option Report := do
  let (p,i,r,no) ← run
  let gs ← questions p i no.caller q.args r.parent
  let hs ← questions p i no.caller q.args no.out
  let zs ← explore (script r no)
  guard (zs.all (observed r no))
  return ⟨p,i,t,r,no,gs,hs,zs⟩

def translate (bs : List UInt8) (q : Request) : Option Report := do
  let (_,_,t) ← verifyTable bs
  assemble q t (execute bs q.depth q.budget q.args q.input q.sizes q.deniedFuel)
    (Draws.verify bs q.depth q.budget q.codes q.fuel)

structure GeneratedAt (bs : List UInt8) (q : Request) (a : Report) : Prop where
  table : verifyTable bs = some (a.core,a.entry,a.table)
  ran : execute bs q.depth q.budget q.args q.input q.sizes q.deniedFuel =
    some (a.core,a.entry,a.yes,a.no)
  granted : questions a.core a.entry a.no.caller q.args a.yes.parent = some a.grant
  refused : questions a.core a.entry a.no.caller q.args a.no.out = some a.refusal
  scan : Registry.check bs q.depth a.entry = some a.core
  cover : Draws.Covers a.core a.entry q.budget q.codes q.fuel (script a.yes a.no) a.leaves
  observedAll : a.leaves.all (observed a.yes a.no) = true

variable {bs : List UInt8} {q : Request} {a : Report}

theorem reconstructed (ok : translate bs q = some a) : GeneratedAt bs q a := by
  simp only [translate,assemble,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists] at ok
  obtain ⟨u,j,t,side,p,i,r,no,ran,gs,first,hs,second,zs,tree,_,all,rfl⟩ := ok
  obtain ⟨rep,root,_⟩ := evaluated ran
  obtain ⟨base,index,_⟩ := ordinaryChecked side
  obtain ⟨w,k,unique,head,scan,cover⟩ := Draws.universal tree
  have a := (rep u).mp ((base u).mpr rfl)
  have b := (rep w).mp ((unique w).mpr rfl)
  subst u w
  cases Option.some.inj (root.symm.trans index)
  cases Option.some.inj (root.symm.trans head)
  exact ⟨side,ran,first,second,scan,cover,all⟩

theorem originalRows {p : Schema.Program} {entry : Nat} {f : Func}
    {args : List Raw.Full.Value} {out : Out} {gs : List Goal.Obligation}
    (made : questions p entry f args out = some gs) :
    ∃ site, siteOf entry out.state = some site ∧
      emit p f args out.memory.live.store out.value site = some gs ∧
      f.ensures ≠ [] ∧ gs.length = f.ensures.length ∧
      AtEach p (env f args out.memory.live.store out.value) site f.ensures gs := by
  obtain ⟨site,read,done⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨ne,_,original⟩ := generated done
  exact ⟨site,read,done,ne,ordered original⟩

#print axioms reconstructed
#print axioms originalRows
end Makoto.S1.Cooperative.Network.Typed.Fork.Invocation
