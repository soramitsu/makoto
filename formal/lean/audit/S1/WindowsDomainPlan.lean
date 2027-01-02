import WindowsDomainAdmissible

/-! Decode once and check the ordinary rows and registry once.
    Only the invocation depends on the parameter values. The row
    equality includes refusal, failed translation and exhausted fuel. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Domain
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Invocation

structure Plan where
  core : Schema.Program
  entry : Nat
  fn : Func
  table : Packet
  inputs : List Tuple

def prepare (bs : List UInt8) (depth limit : Nat) : Option Plan := do
  let (p,i,t) ← verifyTable bs
  guard (Registry.checks p depth && Registry.defined p i)
  let f ← p.fns[i]?
  let args ← enumerate f limit
  return ⟨p,i,f,t,args⟩

def row (k : Plan) (q : Request) (xs : Tuple) : Option Report :=
  let run := yieldAt k.core k.entry q.budget xs q.input q.sizes
  let pair := continuations q.budget xs q.input q.deniedFuel run
  assemble {q with args := xs} k.table pair fun data =>
    Draws.tree Raw.machine k.core q.budget q.codes q.fuel data
      (initial Raw.machine k.core k.entry 0)

variable {bs : List UInt8} {depth limit : Nat} {k : Plan} {q : Request}

theorem prepared (ok : prepare bs depth limit = some k) :
    verifyTable bs = some (k.core,k.entry,k.table) ∧
    (Registry.checks k.core depth && Registry.defined k.core k.entry) = true ∧
    k.core.fns[k.entry]? = some k.fn ∧ enumerate k.fn limit = some k.inputs := by
  simp only [prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists] at ok
  obtain ⟨p,i,t,base,_,ready,f,fn,xs,all,rfl⟩ := ok
  exact ⟨base,ready,fn,all⟩

theorem sameRow (ok : prepare bs q.depth limit = some k) (xs : Tuple) :
    row k q xs = translate bs {q with args := xs} := by
  obtain ⟨table,ready,_⟩ := prepared ok
  obtain ⟨_,root,_⟩ := ordinaryChecked table
  have dec : Raw.decodeAll bs = some k.core := by
    simp only [verifyTable,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at table
    obtain ⟨_,read,_,_,_,_,_,_,_,_,_,_,rfl,_,_⟩ := table
    exact read
  have eq : Draws.verify bs q.depth q.budget q.codes q.fuel =
      fun data : Draws.Inputs Raw.Full.Value =>
        Draws.tree Raw.machine k.core q.budget q.codes q.fuel data
          (initial Raw.machine k.core k.entry 0) := by
    funext data
    simp only [Draws.verify,dec,root,Option.bind_eq_bind,Option.bind_some,ready]
    rfl
  simp only [row,translate,table,Invocation.execute,executeYield,dec,root,Option.bind_eq_bind,
    Option.bind_some,ready,eq]
  rfl

theorem inputsExact (ok : prepare bs depth limit = some k) :
    k.inputs ≠ [] ∧ k.inputs.length ≤ limit ∧ k.inputs.Nodup ∧
      ∀ xs, xs ∈ k.inputs ↔ Static.Admissible k.core k.fn xs ∧ Goal.Within k.core k.fn xs := by
  have gen := (prepared ok).2.2.2
  obtain ⟨ne,bound,all⟩ := enumerated k.core gen
  exact ⟨ne,bound,enumeratedDistinct gen,all⟩

#print axioms prepared
#print axioms sameRow
#print axioms inputsExact
end Makoto.S1.Cooperative.Network.Typed.Fork.Domain
