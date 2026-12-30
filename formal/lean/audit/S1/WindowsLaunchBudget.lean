import WindowsSourceExecutionChecks

/-! An ordinary executable or test needs no supplied proof of its
    precondition. One depth and step bound suffices for the entire
    finite set of total launches at a fixed allocation index and call input. -/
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

def Selected (fid i : Nat) (f : Func) := decide (fid = i) || f.test

def runnable (f : Func) := f.params.isEmpty && f.requires.isEmpty && (!f.test || !f.mayDiverge) &&
  (!f.test || decide (f.ret = .Unit))

def entries (p : Schema.Program) (ids : List Nat) (fid : Nat) :=
  (ordinary p ids).filter fun (g,j) => Selected fid j g

def finiteEntries (p : Schema.Program) (ids : List Nat) (fid : Nat) :=
  (entries p ids fid).filter fun x => !x.1.mayDiverge

def enabled (p : Schema.Program) (ids : List Nat) (fid : Nat) :=
  (entries p ids fid).all (fun item => runnable item.1) &&
    p.fns.zipIdx.all fun (g,j) => !g.test || (g.body.isSome && decide (j ∉ ids))

theorem available (ok : enabled p ids fid = true) (slot : (f,i) ∈ entries p ids fid) :
    Static.Admissible p f [] ∧ Within p f [] ∧ f.requires = [] ∧
    (f.test = true → f.mayDiverge = false) ∧ (f.test = true → f.ret = .Unit) := by
  have ready := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 (f,i) slot
  simp only [runnable,Bool.and_eq_true,List.isEmpty_iff,Bool.not_eq_true',
    Bool.or_eq_true,decide_eq_true_eq] at ready
  obtain ⟨⟨⟨params,pre⟩,finite⟩,unit⟩ := ready
  refine ⟨⟨by simp [params],?_,by simp,by simp⟩,?_,pre,?_,?_⟩
  · intro j v d hit
    simp at hit
  · intro j v d ty hit
    simp at hit
  · intro test
    simpa [test] using finite
  intro test
  simp [test] at unit
  exact unit

theorem listed (ok : enabled p ids fid = true)
    (idx : p.fns[i]? = some f) (test : f.test = true) : (f,i) ∈ entries p ids fid := by
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (f,i)
    (List.mk_mem_zipIdx_iff_getElem?.mpr idx)
  simp [test] at hit
  exact List.mem_filter.mpr ⟨member.mpr ⟨idx,hit⟩,by simp [Selected,test]⟩

def Finishes [Meaning] (bs : Bytes) (p : Schema.Program) (r : WindowsMeaning.Table)
    (f : Func) (i next : Nat) (input : Calls.Oracle) (d s : Nat) :=
  ∀ b : Raw.Budget, d ≤ b.depth → s ≤ b.steps →
    ∀ (host : HostLive.Machine.Obs) w fuel, threshold b ≤ fuel →
      ∀ oracle tape, Dual.Returned bs p r f
        (actual (obs := host) ⟨i,[],b,fuel,next,w,input⟩ oracle tape)

theorem common [Meaning] (xs : List (Func × Nat)) (next : Nat) (input : Calls.Oracle)
    (each : ∀ x ∈ xs, ∃ d s, Finishes bs p r x.1 x.2 next input d s) :
    ∃ d s, ∀ x ∈ xs, Finishes bs p r x.1 x.2 next input d s := by
  induction xs with
  | nil => exact ⟨0,0,by simp⟩
  | cons x xs ih =>
    obtain ⟨d,s,one⟩ := each x (by simp)
    obtain ⟨e,t,rest⟩ := ih (fun z hit => each z (List.mem_cons_of_mem _ hit))
    refine ⟨max d e,max s t,?_⟩
    intro y mem b deep long
    rcases List.mem_cons.mp mem with rfl|tail
    · exact one b (Nat.le_trans (Nat.le_max_left _ _) deep) (Nat.le_trans (Nat.le_max_left _ _) long)
    exact rest y tail b (Nat.le_trans (Nat.le_max_right _ _) deep) (Nat.le_trans (Nat.le_max_right _ _) long)

#print axioms available
#print axioms listed
#print axioms common
end Makoto.S1.WindowsSource.Launch
