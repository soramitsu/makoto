import HostTypedMixedWindows

/-! A discovered task in the paired checker is necessarily the service
    entry and is permitted to diverge. Consequently every total body,
    including a total entry, returns directly with sufficient resources. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
namespace Passage.Frontier.ListenerSteps.Balance
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {left right : Ofuda.Header}
    {R : Typed.Mixed.Property} {m : Meaning} {i : Nat} {f : Func} {code : Raw.Block}
    {args : List Raw.Full.Value}

theorem mixedIndex (ok : inspect bs depth budget slice = some (p,t,ids))
    (idx : p.fns[i]? = some f) (mem : i ∈ ids) :
    p.entry = some i ∧ i = 10 ∧ f.params = [] ∧ f.requires = [] ∧ f.ensures = [] ∧
      (∃ body, f.body = some body) ∧ f.mayDiverge = true := by
  obtain ⟨hit,allowed,_⟩ := inspected.mp ok
  have dec := (Generated.Automatic.accepted.mp hit).1
  simp only [passes,Bool.or_eq_true,List.isEmpty_iff,Bool.and_eq_true,decide_eq_true_eq,
    Option.isSome_iff_exists] at allowed
  rcases allowed with rfl|⟨rfl,q,seen⟩
  · contradiction
  cases List.mem_singleton.mp mem
  obtain ⟨same,_,shape⟩ := Coverage.Transcript.checked (sameCore seen).1
  cases Option.some.inj (dec.symm.trans same)
  obtain ⟨entry,details⟩ := Coverage.Transcript.shape shape idx
  exact ⟨entry,rfl,details⟩

theorem mixedSlot
    (ok : scheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,left,right,fid))
    (idx : p.fns[i]? = some f) (direct : i ≠ fid ∨ f.mayDiverge = false) : i ∉ ids := by
  intro inside
  obtain ⟨pair,_,entry,_⟩ := readScheduled ok
  obtain ⟨main,_,_,_,_,_,may⟩ := mixedIndex (fromPair pair).1 idx inside
  rcases direct with away|must
  · exact away (Option.some.inj (main.symm.trans entry))
  · rw [may] at must
    contradiction

theorem mixedTotal (runs : Typed.Mixed.Realizes R)
    (ok : scheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,left,right,fid))
    (eqs : Goal.Follows p m) (idx : p.fns[i]? = some f) (body : f.body = some code)
    (total : f.mayDiverge = false) (good : Static.Admissible p f args)
    (pre : @Requires m p f args) (next : Nat) (input : Calls.Oracle) :
    ∃ d s, ∀ b : Raw.Budget, d ≤ b.depth → s ≤ b.steps →
      ∀ (obs : Machine.Obs) w fuel, 10 * b.steps + 4 ≤ fuel →
      ∀ oracle (tape : Machine.Tape obs), @Typed.Mixed.Completed obs m R bs p
        (HostReserve.VC.actual ⟨i,args,b,fuel,next,w,input⟩ oracle tape) f := by
  have proof := (mixedScheduled runs ok).2.2.1
  exact (proof.2.2 m eqs next i (mixedSlot ok idx (.inr total))
    f code idx body args good pre input).2 total

#print axioms mixedIndex
#print axioms mixedSlot
#print axioms mixedTotal
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
