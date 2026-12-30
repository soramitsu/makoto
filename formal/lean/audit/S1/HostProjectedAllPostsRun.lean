import HostProjectedAllPostsScan

/-! Lift successful ordinary executions behind every possible
    budget, allocation response and host reply. Preserve explicit limits
    and the uniform completion bound for nondivergent declarations. -/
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

variable {code : Raw.Block} {m : Goal.Meaning}

theorem guardedRun (ok : windows bytes = some (p,t,ids,fid,table))
    (free : i ∉ ids) (idx : p.fns[i]? = some f) (has : f.body = some code)
    (laws : Goal.Follows p m) (evidence : OptionCases.Evidence bytes p f gs)
    (proofs : @Duty.Valid m p gs) : @OptionCases.Runs m bytes p i f := by
  letI := m
  intro next args good pre input
  obtain ⟨safe,total⟩ := (outside ok).2.2 m laws next i free f code idx has args good pre input
  constructor
  · intro b obs w fuel oracle tape
    rcases safe b obs w fuel oracle tape with done | limit
    · exact .inl (OptionCases.delivered laws evidence proofs idx has good pre done)
    exact .inr limit
  intro finite
  obtain ⟨depth,steps,bound⟩ := total finite
  refine ⟨depth,steps,?_⟩
  intro b deep long obs w fuel room oracle tape
  exact OptionCases.delivered laws evidence proofs idx has good pre
    (bound b deep long obs w fuel room oracle tape)

theorem projectedRun (ok : windows bytes = some (p,t,ids,fid,table))
    (free : i ∉ ids) (idx : p.fns[i]? = some f) (has : f.body = some code)
    (laws : Goal.Follows p m) (ret : Ensure.supported f.ret = true)
    (typed : Refinements.body p ids i f = true) (viewed : Fields.clauses p f = true) :
    @Fields.Runs m bytes p i f := by
  letI := m
  obtain ⟨_,_,_,_,_,_,_,_,roots,_⟩ := Goal.Carriers.Live.package ok
  have sizes := (OptionCases.decoded roots).2
  intro next args good pre
  refine ⟨Fields.atEntry viewed typed idx good pre,?_⟩
  intro input
  obtain ⟨safe,total⟩ := (outside ok).2.2 m laws next i free f code idx has args good
    (Refinements.pre pre) input
  constructor
  · intro b obs w fuel oracle tape
    rcases safe b obs w fuel oracle tape with done | limit
    · exact .inl (Fields.delivered viewed typed ret sizes idx has good done)
    exact .inr limit
  intro finite
  obtain ⟨depth,steps,bound⟩ := total finite
  refine ⟨depth,steps,?_⟩
  intro b deep long obs w fuel room oracle tape
  exact Fields.delivered viewed typed ret sizes idx has good
    (bound b deep long obs w fuel room oracle tape)

#print axioms guardedRun
#print axioms projectedRun
end Makoto.S1.HostReserve.Projected.AllPosts
