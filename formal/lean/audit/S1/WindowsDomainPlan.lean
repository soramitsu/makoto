import WindowsDomainSelect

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
  let all ← candidates f limit
  let args ← select p f all
  guard (!args.isEmpty)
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
    k.core.fns[k.entry]? = some k.fn ∧ k.inputs ≠ [] ∧
    ∃ all, candidates k.fn limit = some all ∧ select k.core k.fn all = some k.inputs := by
  simp only [prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists] at ok
  obtain ⟨p,i,t,base,_,ready,f,fn,all,full,xs,chosen,_,someArgs,rfl⟩ := ok
  exact ⟨base,ready,fn,by simpa using someArgs,all,full,chosen⟩

/-- The checked source and task registry are independent of the input
    enumeration. In particular, this premise does not inspect k.inputs. -/
def Ready (bs : List UInt8) (depth : Nat) (k : Plan) : Prop :=
  verifyTable bs = some (k.core,k.entry,k.table) ∧
    (Registry.checks k.core depth && Registry.defined k.core k.entry) = true ∧
    k.core.fns[k.entry]? = some k.fn

theorem ready (ok : prepare bs depth limit = some k) : Ready bs depth k := by
  obtain ⟨table,scan,fn,_⟩ := prepared ok
  exact ⟨table,scan,fn⟩

theorem readyRow (ok : Ready bs q.depth k) (xs : Tuple) :
    row k q xs = translate bs {q with args := xs} := by
  obtain ⟨table,ready,_⟩ := ok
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

theorem sameRow (ok : prepare bs q.depth limit = some k) (xs : Tuple) :
    row k q xs = translate bs {q with args := xs} :=
  readyRow (ready ok) xs

theorem inputsExact (ok : prepare bs depth limit = some k) :
    k.inputs ≠ [] ∧ k.inputs.length ≤ limit ∧ k.inputs.Nodup ∧
      ∀ (m : Goal.Meaning) xs, xs ∈ k.inputs ↔
        Static.Admissible k.core k.fn xs ∧ @Goal.Requires m k.core k.fn xs := by
  obtain ⟨_,_,_,ne,all,gen,filtering⟩ := prepared ok
  obtain ⟨_,bound,full⟩ := candidatesExact k.core gen
  obtain ⟨_,_,_,eq⟩ := candidatesSize gen
  have unique : all.Nodup := eq.symm ▸ uniqueTuples _
  obtain ⟨sub,iff⟩ := selected filtering
  refine ⟨ne,Nat.le_trans sub.length_le bound,unique.sublist sub,?_⟩
  intro m xs
  constructor
  · intro mem
    obtain ⟨legal,ranges⟩ := (full xs).mp (sub.subset mem)
    exact ⟨legal,((iff m xs ranges).mp mem).2⟩
  rintro ⟨legal,req⟩
  exact (iff m xs req.1).mpr ⟨(full xs).mpr ⟨legal,req.1⟩,req⟩

/-- Empty contracts retain the original unfiltered domain in its
    original order, including the zero-argument case. -/
theorem unfiltered (ok : prepare bs depth limit = some k) (empty : k.fn.requires = []) :
    enumerate k.fn limit = some k.inputs := by
  obtain ⟨_,_,_,_,all,full,chosen⟩ := prepared ok
  rw [selectEmpty _ empty] at chosen
  simp [enumerate,empty,guard,full,chosen]

#print axioms unfiltered
#print axioms prepared
#print axioms ready
#print axioms readyRow
#print axioms sameRow
#print axioms inputsExact
end Makoto.S1.Cooperative.Network.Typed.Fork.Domain
