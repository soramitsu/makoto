import HostProjectedAllPostsPackage

/-! An arbitrary admissible request either reaches a checked
    return with its original promises and read evidence, or the
    allocating entry points report the same resource limit. Sufficient
    resources for total bodies are uniform in all host and heap replies. -/
namespace Makoto.S1.HostReserve.Projected.AllPosts
open Schema Raw.Full HostLive.StaticFlow
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Discharged.Binding
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {gs : List Goal.Obligation}
    {i : Nat} {bytes observer : List UInt8} {r : Coverage.Transcript.Route}
    {ids : List Nat} {t : Packet} {fid : Nat} {table : Goal.WindowsMeaning.Table}
open Goal.WindowsMeaning Goal.Carriers Goal.Carriers.Live
open Cooperative.Network

open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)

variable {obs : HostLive.Machine.Obs} {a : HostBox.Request obs} [m : Goal.Meaning]

def Returned (bytes : List UInt8) (p : Schema.Program) (f : Func) (a : HostBox.Request obs) :=
  ∃ ans, HostReserve.enter p a = .success ans ∧ HostReserve.entry bytes a = .success ans ∧
    Typed.MixedReplay p a ans ∧
    Ensure.State p f a.args ans.memory.host.calls.live.store ans.value ∧
    Goal.Promises p f a.args ans.memory.host.calls.live.store ans.value ∧
    Refinements.Postcondition m p f a.args ans.memory.host.calls.live.store ans.value ∧
    let u := Ensure.view f a.args ans.memory.host.calls.live.store ans.value
    (∀ c ∈ f.ensures, Specifications.Demands.Typed.Roots.Starts p m u c.prop) ∧
    ((∀ c ∈ f.ensures, OptionCases.Reads p u c.prop) ∨ Fields.Proper p u f.ensures)

theorem returned (ok : Judgment bytes p t ids fid table)
    (idx : p.fns[a.fid]? = some f) (body : f.body.isSome = true)
    (good : Static.Admissible p f a.args) (pre : Refinements.Precondition m p f a.args)
    (done : OptionCases.Answered bytes p f a ∨ Fields.Answered bytes p f a) :
    Returned bytes p f a := by
  obtain ⟨_,_,_,_,_,_,_,_,roots,_⟩ := Established.package ok.1
  obtain ⟨code,has⟩ := Option.isSome_iff_exists.mp body
  rcases done with ⟨x,run,entry,trace,state,truth,reads⟩ | ⟨x,run,entry,trace,state,truth,fields⟩
  · have checkedRoots := (Specifications.Demands.Typed.Roots.inspected roots).1
    have demands := (Specifications.Demands.Typed.inspected checkedRoots).1
    have bounds := (Specifications.Demands.inspected demands).1
    have scan := (Specifications.inspected (Specifications.Bounds.inspected bounds).1).2
    have typed := (Specifications.atBody scan idx has).1
    exact ⟨x,run,entry,trace,state,truth,Refinements.checkedPost typed idx good run truth,
      fun c mem => (reads c mem).2,.inl fun c mem => (reads c mem).1⟩
  exact ⟨x,run,entry,trace,state,truth,fields.1,
    fun _ mem => Specifications.Demands.Typed.Roots.postcondition roots idx has good pre run mem,.inr fields.2⟩

theorem Judgment.answers (ok : Judgment bytes p t ids fid table) (law : Goal.Follows p m)
    (idx : p.fns[a.fid]? = some f) (body : f.body.isSome = true) (post : f.ensures ≠ [])
    (good : Static.Admissible p f a.args) (pre : Refinements.Precondition m p f a.args) :
    (Returned bytes p f a ∨ Typed.Mixed.Refused bytes p a) ∧
    (f.mayDiverge = false → ∃ depth steps, ∀ b : Raw.Budget,
      depth ≤ b.depth → steps ≤ b.steps →
        ∀ (other : HostLive.Machine.Obs) w fuel, threshold b ≤ fuel →
          ∀ oracle tape, Returned bytes p f
            (actual (obs := other) ⟨a.fid,a.args,b,fuel,a.next,w,a.input⟩ oracle tape)) := by
  obtain ⟨_,_,_,_,_,_,every⟩ := Judgment.package ok
  obtain ⟨_,_,_,_,_,route⟩ := every a.fid f idx body post
  rcases route with ⟨_,_,_,_,runs⟩ | runs
  · obtain ⟨safe,total⟩ := runs m law a.next a.args good (Refinements.pre pre) a.input
    have result : OptionCases.Answered bytes p f a ∨ Typed.Mixed.Refused bytes p a :=
      safe a.budget obs a.world a.fuel a.oracle a.tape
    refine ⟨result.imp_left (fun done => returned ok idx body good pre (.inl done)),?_⟩
    intro finite
    obtain ⟨d,s,finish⟩ := total finite
    exact ⟨d,s,fun b deep long other w fuel room oracle tape =>
      returned ok idx body good pre (.inl (finish b deep long other w fuel room oracle tape))⟩
  obtain ⟨safe,total⟩ := (runs m law a.next a.args good pre).2 a.input
  have result : Fields.Answered bytes p f a ∨ Typed.Mixed.Refused bytes p a :=
    safe a.budget obs a.world a.fuel a.oracle a.tape
  refine ⟨result.imp_left (fun done => returned ok idx body good pre (.inr done)),?_⟩
  intro finite
  obtain ⟨d,s,finish⟩ := total finite
  exact ⟨d,s,fun b deep long other w fuel room oracle tape =>
    returned ok idx body good pre (.inr (finish b deep long other w fuel room oracle tape))⟩

theorem answers (ok : verify bytes = some (p,t,ids,fid,table)) (law : Goal.Follows p m)
    (idx : p.fns[a.fid]? = some f) (body : f.body.isSome = true) (post : f.ensures ≠ [])
    (good : Static.Admissible p f a.args) (pre : Refinements.Precondition m p f a.args) :
    (Returned bytes p f a ∨ Typed.Mixed.Refused bytes p a) ∧
    (f.mayDiverge = false → ∃ depth steps, ∀ b : Raw.Budget,
      depth ≤ b.depth → steps ≤ b.steps →
        ∀ (other : HostLive.Machine.Obs) w fuel, threshold b ≤ fuel →
          ∀ oracle tape, Returned bytes p f
            (actual (obs := other) ⟨a.fid,a.args,b,fuel,a.next,w,a.input⟩ oracle tape)) :=
  Judgment.answers (judgment ok) law idx body post good pre

#print axioms returned
#print axioms Judgment.answers
#print axioms answers
end Makoto.S1.HostReserve.Projected.AllPosts
