import HostLeafBound
import HostFlowOrdinary

/-! A straight sequence of local operations followed by a return takes
    one unit of the ordinary activation allowance per instruction. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 1800000

private def isReturn : StmtKind → Bool
  | .Return _ => true
  | _ => false

def valueLine : Block → Bool
  | [] => false
  | ⟨k,_,_⟩::xs =>
    (isReturn k && xs.isEmpty) || (localOp k && valueLine xs)

variable [Meaning] {p : Schema.Program} {g : Func} {code : Block}
  {x : Window} {s : Store} {d : Full.Change}

private theorem nextPlan {k : StmtKind} {site : Nat} {sp : Schema.Span}
    (p : Schema.Program) (kind : localOp k = true)
    (ran : Calls.inside g s k = .ok d) :
    Raw.plan p d.advice ⟨k,site,sp⟩ = .next := by
  have calm := Goal.calm p ran
  cases k <;> try contradiction
  all_goals simp [Raw.plan,Raw.atom,calm.2.1,calm.2.2]

private theorem boundAt (p : Schema.Program) (g : Func) (ok : valueLine code = true)
    (atCode : machine.rest x = code) : Bound p g [.block x] s code.length := by
  induction code generalizing s x with
  | nil => contradiction
  | cons stmt xs ih =>
    obtain ⟨k,site,sp⟩ := stmt
    obtain ⟨y,found,after⟩ := unroll atCode
    rw [List.length_cons,Bound]
    intro d ran none typed c b top fresh _
    simp only [Goal.effect,effectAt,found] at ran
    change Calls.inside g s k = .ok d at ran
    rw [valueLine,Bool.or_eq_true] at ok
    rcases ok with stop | more
    · have final := (Bool.and_eq_true_iff.mp stop).1
      cases k <;> try contradiction
      rename_i arg
      cases arg <;> simp only [Calls.inside,Full.perform,bindOk,mustOk,pureOk,Prod.exists] at ran
      all_goals obtain ⟨_,_,_,rfl⟩ := ran; contradiction
    · obtain ⟨kind,rest⟩ := Bool.and_eq_true_iff.mp more
      rw [Static.fetched' top found (Goal.ticking fresh top found) (Goal.calm p ran).1,
        nextPlan p kind ran]
      exact ih rest after

theorem valueBound (p : Schema.Program) (g : Func) (s : Store) (ok : valueLine code = true) :
    Bound p g [.block (machine.start code)] s code.length :=
  boundAt p g ok (machine.init code)

theorem valueTwo (ok : valueLine code = true) (size : code.length = 2) :
    ∀ v, Goal.Suits p g [v] → Goal.Requires p g [v] →
      Bound p g [.block (machine.start code)] (Goal.loaded g [v]) 2 := by
  intro v _ _
  rw [← size]
  exact valueBound p g _ ok

end Makoto.S1.HostLive.StaticFlow.Sequence
