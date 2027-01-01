import WindowsLaunchBudget

/-! Ordinary entry points and tests start with no user-supplied
    arguments, model, admissibility proof or contract hypothesis. -/
namespace Makoto.S1.WindowsSource.Launch
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Coverage.Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance
open WindowsPair WindowsMeaning Carriers Carriers.Live
open NativeProof EvidenceReplay
open Erased.Interleaved.Table.Compound.Recursive
open HostReserve.Projected
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {t : Packet} {ids : List Nat} {fid : Nat}
    {r : WindowsMeaning.Table}

open Generated CoreVC.Native
variable {xf yf prelude : Bytes} {xs ys : List Bytes} {x y : Ofuda.Files.Ledger}

open Execution
open HostReserve.Projected.OrdinaryBodies
open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)
variable {i : Nat} {f : Func} {m : Meaning}

def ready (p : Schema.Program) (ids : List Nat) (fid : Nat) :=
  enabled p ids fid && (p.fns[fid]?).any (fun f => f.body.isSome)

def Begins (bs : Bytes) (p : Schema.Program) (ids : List Nat) (fid : Nat)
    (r : WindowsMeaning.Table) :=
  ∃ m : Meaning, Transports p r m ∧
    (∀ x ∈ entries p ids fid, @Dual.Responses m bs p r x.2 x.1 []) ∧
    ∀ next input, ∃ d s, ∀ x ∈ finiteEntries p ids fid,
      @Finishes m bs p r x.1 x.2 next input d s

theorem starts (ok : enabled p ids fid = true) (done : Dual.Correct bs p t ids r) :
    Begins bs p ids fid r := by
  obtain ⟨law,rule,_,every⟩ := done
  letI : Meaning := law
  have start : ∀ x ∈ entries p ids fid, Dual.Responses bs p r x.2 x.1 [] := by
    rintro ⟨g,j⟩ slot
    obtain ⟨good,small,pre,_⟩ := available ok slot
    apply every j g (List.mem_filter.mp slot).1 [] good small
    simp [pre,Exposed.Pass]
  refine ⟨law,rule,start,?_⟩
  intro next input
  apply common
  rintro ⟨g,j⟩ slot
  obtain ⟨mem,finite⟩ := List.mem_filter.mp slot
  exact (start (g,j) mem next input).2 (by simpa using finite)

theorem located (ok : ready p ids fid = true) :
    (fid ∈ ids ∨ ∃ f, (f,fid) ∈ entries p ids fid) ∧
    ∀ i f, p.fns[i]? = some f → f.test = true → (f,i) ∈ entries p ids fid ∧ f.ret = .Unit := by
  obtain ⟨all,root⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · by_cases h : fid ∈ ids
    · exact .inl h
    simp only [Option.any_eq_true] at root
    obtain ⟨f,idx,body⟩ := root
    exact .inr ⟨f,List.mem_filter.mpr ⟨member.mpr ⟨idx,body,h⟩,by simp [Selected]⟩⟩
  intro j g idx test
  have slot := listed all idx test
  exact ⟨slot,(available all slot).2.2.2.2 test⟩

theorem unit [Meaning] (ok : enabled p ids fid = true) (start : (f,i) ∈ entries p ids fid)
    (test : f.test = true) {obs : HostLive.Machine.Obs} {job : HostBox.Request obs}
    (done : Dual.Returned bs p r f job) :
    ∃ out, HostReserve.entry bs job = .success out ∧ out.value = Raw.Full.unit := by
  obtain ⟨_,out,run,_,_,value,_⟩ := done
  exact ⟨out,run,value ((available ok start).2.2.2.2 test)⟩

#print axioms starts
#print axioms located
#print axioms unit
end Makoto.S1.WindowsSource.Launch
