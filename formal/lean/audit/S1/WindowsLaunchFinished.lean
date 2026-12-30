import WindowsLaunchProgram

/-! For the checked total executable and unit tests, provide actual returns
    including the unit value for each test. A scheduled executable
    remains subject to its own service semantics. -/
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

def Finished (bs : Bytes) (p : Schema.Program) (ids : List Nat) (fid : Nat) :=
  ∃ declared : Meaning, Follows p declared ∧ ∀ next input, ∃ d s, ∀ i f, p.fns[i]? = some f →
    ((i = fid ∧ i ∉ ids ∧ f.mayDiverge = false) ∨ f.test = true) →
    ∀ b : Raw.Budget, d ≤ b.depth → s ≤ b.steps →
      ∀ (host : HostLive.Machine.Obs) w fuel, threshold b ≤ fuel →
        ∀ oracle tape,
          let job := actual (obs := host) ⟨i,[],b,fuel,next,w,input⟩ oracle tape
          ∃ out, HostReserve.entry bs job = .success out ∧ Dual.Driven p f job out ∧
            Static.Has p false f.ret out.value ∧ (f.test = true → out.value = Raw.Full.unit) ∧
            @Raw.Full.Goal.Promises declared p f [] out.memory.host.calls.live.store out.value

theorem completed (run : ready p ids fid = true) (start : Begins bs p ids fid r) :
    Finished bs p ids fid := by
  obtain ⟨law,rules,_,all⟩ := start
  refine ⟨law,rules.1,?_⟩
  intro next input
  obtain ⟨d,s,enough⟩ := all next input
  refine ⟨d,s,?_⟩
  intro j g atIndex which b deep steps host w fuel room oracle tape
  have choice : (g,j) ∈ finiteEntries p ids fid := by
    apply List.mem_filter.mpr
    rcases which with ⟨rfl,ordinary,finite⟩|test
    · obtain h|⟨f,slot⟩ := (located run).1
      · contradiction
      cases Option.some.inj ((member.mp (List.mem_filter.mp slot).1).1.symm.trans atIndex)
      exact ⟨slot,by simp [finite]⟩
    have called := ((located run).2 _ _ atIndex test).1
    have finite := (available (Bool.and_eq_true_iff.mp run).1 called).2.2.2.1 test
    exact ⟨called,by simp [finite]⟩
  obtain ⟨_,out,entry,drive,typed,void,post⟩ :=
    enough (g,j) choice b deep steps host w fuel room oracle tape
  exact ⟨out,entry,drive,typed,fun isTest =>
    void ((located run).2 j g atIndex isTest).2,post⟩

theorem tested (info : FullResult bs p t ids fid r) (ok : ready p ids fid = true) :
    Correct bs p ∧ Begins bs p ids fid r ∧ Finished bs p ids fid := by
  have start := starts (Bool.and_eq_true_iff.mp ok).1 info.2.1
  exact ⟨info.1,start,completed ok start⟩

theorem executable {a : ValidatorBridge.Flow.Joins.Standalone.Audit}
    (read : validate bs = some (p,t,ids,fid,r,a)) (ok : ready p ids fid = true) :
    Generated.AllGoals p t → Correct bs p ∧ Finished bs p ids fid := by
  intro claims
  obtain ⟨result,_,finished⟩ := tested (soundness read claims) ok
  exact ⟨result,finished⟩

#print axioms completed
#print axioms tested
#print axioms executable
end Makoto.S1.WindowsSource.Launch
