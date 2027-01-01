import HostScheduleResultWindowsTransfer
import WindowsWorkerWait

/-! Match a cooperative join with the Windows list from publication up to
    first delivery. Between consecutive observations, other workers may
    change the registry arbitrarily. Scheduling the receiver determines
    where to take the successful collection step in the list model.
    This is an existence result, not a proof that an OS wait succeeds. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results
open Schema
open Makoto.S1.Cooperative.Lifecycle.Windows
namespace Handover
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {c : Codes V} {x : System C V} {i k j : Nat} {v : V} {s : Links.State V}

/-- Other actions can include any number of spawns, including rollbacks.
    Postpone collection so a matching step can be taken when the
    cooperative receiver is selected. -/
def Delay (s : Links.State V) (k j : Nat) (next : Links.State V → Prop) :=
  ∀ xs t, Links.Trace s xs t →
    (∀ value, (Event.collect j, Effect.copy j value) ∉ xs.flatMap (actions k)) →
    next t

def Copied (s : Links.State V) (k j : Nat) (v : V) :=
  ∃ u, Links.Step s (.update k (.collect j) (.copy j v)) u ∧
    Links.Valid u ∧ Links.find k u.rows = none ∧
    ∀ (tail : List (Lifecycle.Windows.Change V)) z, Links.Trace u tail z →
      Links.find k z.rows = none ∧ tail.flatMap (actions k) = []

theorem delayed {next : Links.State V → Prop} (ok : Links.Valid s)
    (row : Links.find k s.rows = held j (some v))
    (cont : ∀ t, Links.Valid t → Links.find k t.rows = held j (some v) → next t) :
    Delay s k j next := by
  intro xs t trace pending
  rcases Links.reservation ok row trace with ⟨_,saved⟩ | ⟨taken,_⟩
  · exact cont t (Links.projects ok trace).1 saved
  · exact False.elim (pending v (by rw [taken]; exact List.mem_cons_self))

theorem immediate {pool : Pool V} (ok : Links.Valid s) (child : 1 < k)
    (row : Links.find k s.rows = held j (some v))
    (got : Delivered pool i v) :
    Delay s k j (fun t => Delivered pool i v ∧ Copied t k j v) :=
  delayed ok row (fun _ valid hit => ⟨got,Links.collect valid child hit⟩)

/-- A cut which remains buffered keeps the same worker and payload.
    A delivered cut admits a copy and permanent removal. No more cuts
    are required once the first delivery has taken place. -/
def Follows [DecidableEq V] (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (c : Codes V) (i k j : Nat) (v : V) :
    List (Answer V) → System C V → Links.State V → Prop
  | [], x, s =>
    Delay s k j (fun t => Buffered x.pool i v ∧ Links.find k t.rows = held j (some v))
  | a :: rest, x, s =>
    Delay s k j (fun t =>
      Buffered x.pool i v ∧ i ≠ x.pool.current.id ∧ Links.find k t.rows = held j (some v) ∧
      let z := tick cur p b c x a
      (Delay t k j (fun u => Delivered z.pool i v ∧ Copied u k j v) ∨
        Follows cur p b c i k j v rest z t))

variable [DecidableEq V]

theorem follow {rest : List (Answer V)}
    (ok : Links.Valid s) (child : 1 < k) (row : Links.find k s.rows = held j (some v))
    (keep : UntilSelection cur p b c x i v rest) :
    Follows cur p b c i k j v rest x s := by
  induction rest generalizing s x with
  | nil =>
    exact delayed ok row (fun _ _ hit => ⟨keep,hit⟩)
  | cons a rest ih =>
    obtain ⟨saved,other,next⟩ := keep
    refine delayed ok row (fun t good found => ⟨saved,other,found,?_⟩)
    rcases next with got | waiting
    · exact .inl (immediate good child found got)
    exact .inr (ih good found waiting)

open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Coverage.Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance.WindowsPair
open Raw.Full.Goal
open Raw.Full.Goal.WindowsMeaning
open NativeProof EvidenceReplay Generated

variable {bsCore : List UInt8} {tPacket : Packet} {ids : List Nat} {fid : Nat}
    {r : WindowsMeaning.Table} {joiner : Thread Unit V} {a : Answer V} {y : Raw.Config C}

/-- Worker identities need not coincide across models. In particular
    failed thread creation can leave holes in Windows numbering. The
    reserved list row and the checked cooperative waiter must correspond. -/
theorem windowsDelivery
    (ok : Raw.Full.Goal.Carriers.Live.windows bsCore = some (p,tPacket,ids,fid,r))
    (seed : Seed) (before rest : List (Answer V))
    (arrived : run cur p b c (initial cur p fid seed) before = x)
    (seen : x.stack x.pool.current.id = some y)
    (worker : x.pool.current.id ≠ 1) (found : waitingFor x.pool = some joiner)
    (done : (event cur p b x.pool a y).status = .returned)
    (live : (run cur p b c x (a :: rest)).pool.stop = .live)
    (identity : Nat → Nat)
    {past : List (Lifecycle.Windows.Change V)} (trace : Links.Trace Links.start past s)
    (row : Links.find (identity x.pool.current.id) s.rows =
      held (identity joiner.status.id) none) :
    let z := tick cur p b c x a
    let k := identity x.pool.current.id
    let j := identity joiner.status.id
    p.entry = some fid ∧ Generated.AllGoals p tPacket ∧
    Handed cur p b x z joiner a.value fid before.length ∧
    1 < k ∧ k ≠ j ∧
    ∃ t, Links.Step s (.update k (.finish a.value) .keep) t ∧
      Links.Valid t ∧ Links.find k t.rows = held j (some a.value) ∧
      (Delay t k j (fun u => Delivered z.pool joiner.status.id a.value ∧ Copied u k j a.value) ∨
        Follows cur p b c joiner.status.id k j a.value rest z t) := by
  obtain ⟨source,_⟩ := Raw.Full.Goal.Carriers.Live.decided.mp ok
  obtain ⟨index,checked⟩ := sourceEntry source
  have now : x.pool.stop = .live := by
    apply Classical.byContradiction
    intro bad
    rw [stopped _ _ _ _ _ _ bad] at live
    contradiction
  obtain ⟨hand,next⟩ := transfers checked seed before rest arrived now seen worker found done live
  have child := Links.workerId (Links.reachable trace).1 row
  obtain ⟨t,finish,valid,heldRow⟩ := Links.publish (Links.reachable trace).1 child row a.value
  refine ⟨index,(Raw.Full.Goal.Carriers.Live.coreRows ok).2,hand,child,Links.distinct trace row,
    t,finish,valid,heldRow,?_⟩
  rcases next with got | waiting
  · exact .inl (immediate valid child heldRow got)
  exact .inr (follow valid child heldRow waiting)

#print axioms delayed
#print axioms immediate
#print axioms follow
#print axioms windowsDelivery
end Handover
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
