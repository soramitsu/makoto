import HostCellRelayRetimed

/-! Normalize only the shape of the task table at publication.
    The actual cell registry and the parent's remaining replies
    stay in the staged machine. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Suffix
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor Constructor.Entry
open Constructor.Entry.Transcript (agrees unused later)
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt grant root)
open Nested.After.Minimum
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {s : Mutex.Chain} {header launch z child w : Start} {o : Heap.Oracle}
    {tape : Race.Tape}
variable {decl : Func} {deny accept : Post.Config} {body : EchoStart.Body} {sp : Span}
    {bs : List UInt8}

variable {p : Schema.Program} {f : Func} {rs : Race.Tape}
variable {c : Raw.Config Raw.Window} {t : Store} {report : Transcript.Report emptyObs}
    {machine : Mutex.Machine} {replies : Race.Tape}

open Origin (flow pool)

theorem resumedPool {a : Table} (only : Choices.Solo a (later (s.success o) rs))
    (same : a.cells = (s.finished o).cells) (size : a.tasks.next = 2)
    (v : Start) : a.resume 1 10 v = incoming s o v := by
  simp only [incoming,Tasks.Pool.resume,Tasks.Table.put,Tasks.Pool.mk.injEq,
    Tasks.Table.mk.injEq,same,size,and_true]
  refine ⟨rfl,?_⟩
  funext i
  by_cases eq : i = 1
  · subst i; rfl
  simp only [if_neg eq,only.2 i eq]
  simpa only [incoming,Tasks.Pool.resume,Tasks.Table.put,if_neg eq] using
    (Choices.incomingOnly (s := s) (o := o) (a := v)).2 i eq |>.symm

theorem fixed (input : Mutex.Accept.inspect p = some (s,header,launch,z,child))
    (slot : p.fns[10]? = some f)
    (pub : Transcript.Published p s report f c t o replies)
    (grants : (o 0 && o 1) = true)
    (agree : agrees (unused replies report.log) (route p f (s.success grant) header)) :
    Joined.Fixed (flow p f o machine tape) 39 (Origin.initial f c t o replies)
      (pool (arrived s o launch
        (unused (unused replies report.log) (route p f (s.success grant) header)))) := by
  have setup := pub.2.2 machine tape
  simp only [grants,ite_true] at setup
  obtain ⟨a,path,only,cells,size⟩ := setup
  have row := only.row (turn (tape := tape) (o := o) input slot agree)
  refine path.append (.go ?_ (.here _))
  intro y
  constructor
  · intro next
    cases next with
    | service move =>
      rw [(Choices.onlyStep row).mp move,resumedPool only cells size]
  · rintro rfl
    unfold pool arrived
    rw [← resumedPool only cells size]
    exact .service ((Choices.onlyStep row).mpr rfl)

theorem denial (pub : Transcript.Published p s report f c t o replies)
    (no : (o 0 && o 1) = false) :
    Joined.Finishes (flow p f o machine tape) (destination o) (32 + Race.turns o)
        (Origin.initial f c t o replies) ∧
    ∀ k x, Joined.Path (flow p f o machine tape) (Origin.initial f c t o replies) k x →
      Origin.Alone x ∧ k ≤ (if o 0 then 38 else 35) := by
  have setup := pub.2.2 machine tape
  simp only [no,Bool.false_eq_true,ite_false] at setup
  obtain ⟨fixed,done⟩ := setup
  have count : 32 + Race.turns o = (if o 0 then 38 else 35) := by
    simp only [Race.turns,no,Bool.false_eq_true,ite_false]
    split <;> rfl
  refine ⟨count.symm ▸ done,?_⟩
  intro k x path
  rcases Origin.split fixed (by trivial) path with ⟨lt,alone⟩|⟨j,len,after⟩
  · exact ⟨alone,by omega⟩
  simp only [destination,Decision.verdict,no,Bool.false_eq_true,ite_false] at after
  rcases after.first with ⟨rfl,rfl⟩|⟨_,_,_,next,_⟩
  · exact ⟨by trivial,by omega⟩
  exact False.elim (Transcript.closedExit _ next)

#print axioms resumedPool
#print axioms fixed
#print axioms denial
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Suffix
