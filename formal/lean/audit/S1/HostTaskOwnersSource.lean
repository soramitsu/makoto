import HostTaskOwners
import HostTaskCall

/-! A scheduler may invoke any verified package entry on an admissible
    argument list. A caller handles the budget cutoff explicitly.
    Successful calls promise only the declared source clauses. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Owners
open Raw.Full.SharedHeap Raw.Full.SharedHeap.Schedule
open HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

variable {Q V : Type} [DecidableEq V] {p : Schema.Program} {obs : Obs}
  {D : Driver Q V obs} {S : Spec Q V} {view : Raw.Full.SharedHeap.Schedule.View Q V}
  {q : Q} {root tag i : Nat} {a : Tasks.Pool (Frame Q) V} {s : Raw.Full.SharedHeap.State}

open Tasks.Rights
variable [Raw.Full.Goal.Meaning]

def requests (p : Schema.Program) (D : Driver Q V obs) (S : Spec Q V) : Prop :=
  ∀ tag q, S.frame tag q →
    match D.issue q with
    | .schedule act =>
      act.goals (normal D) S.toSpec tag ∧ Transfer S.permits (normal D) q act ∧ Replies act
    | .call arg =>
      0 < arg.budget.depth ∧ allowed D S tag q .limit ∧
        ∃ f, Entry p f arg ∧ delivers p D S tag q f arg.args

theorem prepared (all : ∀ next, Package.AllGoals p next) (req : requests p D S) :
    rules p D S := by
  intro tag q h
  have ok := req tag q h
  cases issue : D.issue q with
  | schedule act => rw [issue] at ok; exact ok
  | call arg =>
    rw [issue] at ok
    obtain ⟨pos,stop,f,entry,next⟩ := ok
    exact callSafe (all _) entry pos next stop

theorem source (all : ∀ next, Package.AllGoals p next) (req : requests p D S)
    (balance : Obligations view D S root) (entry : S.frame root q) (empty : Empty S.permits q)
    (good : Good s) (refs : s.refs.Perm (view.stack q)) :
    Checked (lift view) (machine p D) (spec p D S) (rights S.permits) root (.task q) s :=
  checked (prepared all req) balance entry empty good refs

#print axioms source
end Makoto.S1.HostReserve.VC.Scheduled.Owners
