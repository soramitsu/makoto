import HostCellRelaySelect

/-! The actual parent action converts the accepted task id to the
    source option and consumes the last two parent ticks. It edits
    only its own task slot and preserves the whole-pool registry. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open SharedHeap.Schedule
open Owners (pair forkedTable baseTable)
open Nested.After
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {name : Nat → Nat}
    {k : List (Raw.Frame Raw.Window)} {a u : Table} {q t : Start}

structure Change (p : Schema.Program) (b : Raw.Budget) (name : Nat → Nat) (q t : Start) : Prop where
  before : (Owners.view name).stack q = pair name
  after : (Owners.view name).stack t = pair name
  move : (mixed p b).dispatch q = .next t
  cutoff : (mixed p b).dispatch t = .fault .limit

theorem change {s : Mutex.Chain} {header launch z child : Start} {accept final : Post.Config}
    (h : Scheduled p grant s header launch z child)
    (path : Post.validate p z (Post.selected true) = some (accept,final))
    (b : Raw.Budget) (name : Nat → Nat) :
    Change p b name (Mutex.Accept.back z (some 2)) (Choices.held z true accept) := by
  have post := (Post.fromSpawn h true path).1
  have act : (Choices.legacy p grant).dispatch (Mutex.Accept.back z (some 2)) =
      .next (Choices.held z true accept) := post.dispatch h.callerId h.memory
  have first : (Mutex.Accept.back z (some 2)).aux 1 = none := by
    obtain ⟨_,_,_,_,_,_,_,_,slots⟩ := h.selected true
    exact slots 1 (by decide)
  have second : (Choices.held z true accept).aux 1 = none := rfl
  refine ⟨Owners.replyRefs h name true,Owners.pauseRefs name _ _ _,?_,?_⟩
  · simp [mixed,first,PostCount.machine,Complete.machine,Positive.host,Choices.machine,act,
      Choices.route]
  rw [mixed]
  simp only [second,Option.isSome_none,Bool.false_eq_true,if_false]
  exact Choices.cutoff (z := z) post.path

theorem move (h : Change p b name q t) (live : a.tasks.read 1 = some (.live 10 q)) :
    (∀ out, Choices.Chosen (mixed p b) a 1 out ↔ out = .running (a.resume 1 10 t)) ∧
    ∀ d, Tasks.Selection.select (mixed p b) a 1 d = some (a.resume 1 10 t) := by
  constructor
  · intro out
    constructor
    · rintro ⟨_,_,read,fire⟩
      cases Option.some.inj (read.symm.trans live)
      rw [h.move] at fire
      cases fire
      rfl
    · rintro rfl
      exact ⟨10,q,live,by rw [h.move]; exact .next⟩
  intro d
  simp [Tasks.Selection.select,live,h.move,Tasks.Selection.next]

theorem cutoff (h : Change p b name q t) (live : a.tasks.read 1 = some (.live 10 t)) :
    (∀ out, Choices.Chosen (mixed p b) a 1 out ↔ out = .fault .limit) ∧
    ∀ d, Tasks.Selection.select (mixed p b) a 1 d = none := by
  constructor
  · intro out
    constructor
    · rintro ⟨_,_,read,fire⟩
      cases Option.some.inj (read.symm.trans live)
      rw [h.cutoff] at fire
      cases fire
      rfl
    · rintro rfl
      exact ⟨10,t,live,by rw [h.cutoff]; exact .fault⟩
  intro d
  simp [Tasks.Selection.select,live,h.cutoff,Tasks.Selection.next]

def book (name : Nat → Nat) (r : Table) : SharedHeap.State :=
  match r.tasks.read 2 with
  | some (.done _ _) => baseTable name
  | _ => forkedTable name

theorem covered (acc : Registry.Account p f k name b a u) :
    Aligned (Owners.view name) (book name u) u.tasks := by
  rcases acc with ⟨_,read,_,_,current,_⟩|⟨read,_,_,_,_,current,_⟩
  · rw [book,read]; exact current
  rw [book,read]; exact current

theorem retained (h : Change p b name q t) (idx : 1 < a.tasks.next)
    (live : a.tasks.read 1 = some (.live 10 q))
    (prior : Aligned (Owners.view name) (book name a) a.tasks) :
    let u := a.resume 1 10 t
    Update (Owners.view name) (book name a) a.tasks (book name u) u.tasks ∧
      Aligned (Owners.view name) (book name u) u.tasks ∧
      ∀ id, (Owners.view name).count u.tasks id = (Owners.view name).count a.tasks id := by
  intro u
  have step : Update (Owners.view name) (book name a) a.tasks (book name a) u.tasks := by
    refine Update.edit (i := 1) (dest := some (.live 10 t)) idx ?_
    rw [live]
    simp only [View.ids,h.before,h.after]
    exact SharedHeap.Balance.refl prior.good _
  have kept := (preserve prior step).1
  exact ⟨step,kept,fun i => (kept.count i).symm.trans (prior.count i)⟩

#print axioms change
#print axioms move
#print axioms cutoff
#print axioms covered
#print axioms retained
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
