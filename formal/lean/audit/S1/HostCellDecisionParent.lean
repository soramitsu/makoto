import HostCellDecisionRead

/-! The worker leaves the parent runnable. Selecting the parent after
    its option conversion reproduces the ordinary interpreter's exact
    step limit, including the raw advice and the selected continuation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open Choices
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {o : Heap.Oracle} {g : Func} {b : Goal.EchoStart.Body}
    {s : Chain} {header launch z child w : Start} {a u : Table} {k : Nat}
    {deny accept finalN finalY : Post.Config}

abbrev host (p : Schema.Program) (o : Heap.Oracle) :=
  Choices.machine p o (WorkerTurn.handle p)

theorem Response.enabled (res : Response p b w a u)
    (d : Child.Dispatch p g b z root.budget cells 1 0 child w)
    (h : Scheduled p o s header launch z child)
    (yes : Post.validate p z (Post.selected true) = some (accept,finalY))
    (stage : Stage (incoming s o launch) z child w deny accept a k)
    (live : a.tasks.read 2 = some (.live 14 w)) :
    ∃ out, Chosen (host p o) u 1 out := by
  have ne : child ≠ w := by
    intro eq
    have before : child.data.host.calls.live.fid = 14 := by rw [d.caller]
    have after : w.data.host.calls.live.fid = 7 := by rw [d.service]
    rw [eq,after] at before
    contradiction
  have parent : u.tasks.read 1 = some (.live 10 (back z (some 2))) ∨
      u.tasks.read 1 = some (.live 10 (Choices.held z true accept)) := by
    rw [res.parent]
    cases stage with
    | fork | refused | closed =>
      change none = some (.live 14 w : Tasks.Thread Start Raw.Full.Value) at live
      contradiction
    | granted | parentFirst =>
      change some (.live 14 child : Tasks.Thread Start Raw.Full.Value) = some (.live 14 w) at live
      cases live
      contradiction
    | childFirst => exact .inl rfl
    | together => exact .inr rfl
  have post := (Post.fromSpawn h true yes).1
  rcases parent with waiting|done
  · have move : (legacy p o).dispatch (back z (some 2)) = .next (Choices.held z true accept) :=
      post.dispatch h.callerId h.memory
    refine ⟨.running (u.resume 1 10 (Choices.held z true accept)),_,_,waiting,?_⟩
    simp only [host,Choices.machine,move]
    exact .next
  · refine ⟨.fault .limit,_,_,done,?_⟩
    rw [Choices.held,cutoff (z := z) post.path]
    exact .fault

def LimitAt (p : Schema.Program) (a : Table) (z : Start) (deny accept : Post.Config) :=
  ∃ yes : Bool, let j := Post.selected yes
    let q := Post.suspended z j (if yes then accept else deny)
    a.tasks.read 1 = some (.live 10 q) ∧ q.ctrl.ticks = 64 ∧
      spent Raw.machine root.budget q.ctrl = true ∧
      (Raw.step Raw.machine p root.budget (Post.advice j (Post.nextSite j)) q.ctrl).status = .abort .steps

theorem parentLimit (h : Scheduled p o s header launch z child)
    (no : Post.validate p z (Post.selected false) = some (deny,finalN))
    (yes : Post.validate p z (Post.selected true) = some (accept,finalY))
    (rows : Exhaustive (host p o) (incoming s o launch) z child w deny accept (WorkerTurn.handle p))
    (stage : Stage (incoming s o launch) z child w deny accept a k)
    (chosen : Chosen (host p o) a 1 (.fault .limit)) :
    LimitAt p a z deny accept := by
  have hit := (Post.fromSpawn h true yes).1.path
  have missed := (Post.fromSpawn h false no).1.path
  cases stage with
  | fork =>
    rcases (rows.start.choices _ _).mp chosen with ⟨_,fire⟩|⟨eq,_⟩
    · cases fire
    · contradiction
  | refused =>
    rcases (rows.refused.choices _ _).mp chosen with ⟨_,fire⟩|⟨eq,_⟩
    · cases fire
    · contradiction
  | granted =>
    rcases (rows.granted.choices _ _).mp chosen with ⟨_,fire⟩|⟨eq,_⟩
    · cases fire
    · contradiction
  | childFirst =>
    rcases (rows.childFirst.choices _ _).mp chosen with ⟨_,fire⟩|⟨eq,_⟩
    · cases fire
    · contradiction
  | closed => exact ⟨false,rfl,missed.ticks,missed.spent,missed.rejected⟩
  | parentFirst | together => exact ⟨true,rfl,hit.ticks,hit.spent,hit.rejected⟩

#print axioms Response.enabled
#print axioms parentLimit
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
