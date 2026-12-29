import HostCellParserData

/-! Run the nested activation with the original root budget. Stop on
    the first spent control or when the actual return pops one frame.
    Interpreter fuel exhaustion remains a separate, failed result. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Parser
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

inductive Result where
  | limit (c : Cursor) (m : WorkerTurn.Mem)
  | returned (c : Cursor) (m : WorkerTurn.Mem)

def run (p : Schema.Program) (frame : Func) : Nat → Cursor → WorkerTurn.Mem → Option Result
  | 0,_,_ => none
  | fuel+1,c,m => do
    if spent Raw.machine root.budget c then return .limit c m
    let .ok ⟨u,a,none⟩ := effectAt Raw.machine (HostLive.Machine.engine emptyObs) p frame m c.live.stack
      | none
    let event := Raw.step Raw.machine p root.budget a c
    let .running := event.status | none
    if event.state.saved.length < c.saved.length then return .returned event.state u
    run p frame fuel event.state u

def real (x : Context) (c : Cursor) := embed (x.caller::x.below) c

def Valid (x : Context) (result : Store) : Result → Prop
  | .limit c m => c.ticks = 64 ∧ spent Raw.machine root.budget c = true ∧
      c.saved = x.caller::x.below ∧ ∃ s, m = active x s
  | .returned c m => c.live = x.caller ∧ c.saved = x.below ∧
      27 < c.ticks ∧ c.ticks ≤ 64 ∧ m = back x result

variable {p : Schema.Program} {x : Context} {s t : Store}
    {g : Func} {a : Raw.Advice} {c : Cursor} {n : Nat}

theorem within (now : c.ticks ≤ 64) (room : spent Raw.machine root.budget c = false)
    (go : (Raw.step Raw.machine p root.budget a c).status = .running) :
    (Raw.step Raw.machine p root.budget a c).state.ticks ≤ 64 := by
  cases top : c.live.stack with
  | nil => simp [Raw.step,top,Raw.dispatch,Raw.stop] at go
  | cons h k =>
    simp only [Raw.step,top,Raw.dispatch] at go ⊢
    cases h with
    | loop l phase =>
      cases phase <;> simp only [Raw.phaseStep,Raw.moving,Raw.Config.set,Raw.stop]
      · have : c.ticks < 64 := by simpa [spent,top,root] using room
        split <;> exact this
      · split <;> first | exact now | split <;> exact now
      · exact now
    | block w =>
      dsimp only
      cases found : Raw.machine.fetch w with
      | none => exact now
      | some pair =>
        have : c.ticks < 64 := by simpa [spent,top,found,root] using room
        obtain ⟨stmt,next⟩ := pair
        simp only [Raw.fetch]
        split
        · exact now
        · split
          · exact this
          · rw [(Raw.actionCost ..).2]
            exact this

theorem atLimit (now : (real x c).ticks ≤ 64) (full : spent Raw.machine root.budget (real x c) = true) :
    (real x c).ticks = 64 := by
  have lt : 64 ≤ (real x c).ticks := by
    unfold spent at full
    split at full
    · exact of_decide_eq_true (Bool.and_eq_true_iff.mp full).2
    · exact of_decide_eq_true full
    · contradiction
  omega

theorem step (room : spent Raw.machine root.budget (real x c) = false)
    (data : effectAt Raw.machine (HostLive.Machine.engine emptyObs) p g (active x s) c.live.stack =
      .ok ⟨active x t,a,none⟩)
    {u : Cursor} (go : (Raw.step Raw.machine p root.budget a (real x c)).status = .running)
    (eq : (Raw.step Raw.machine p root.budget a (real x c)).state = real x u) :
    run p g (n+1) (real x c) (active x s) = run p g n (real x u) (active x t) := by
  have data' : effectAt Raw.machine (HostLive.Machine.engine emptyObs) p g (active x s)
      (real x c).live.stack = _ := data
  rw [run]
  simp only [room,Bool.false_eq_true,if_false,data',go,eq]
  simp [real,embed]

theorem last (now : (real x c).ticks ≤ 64) (room : spent Raw.machine root.budget (real x c) = false)
    (data : effectAt Raw.machine (HostLive.Machine.engine emptyObs) p g (active x s) c.live.stack =
      .ok ⟨back x t,{},none⟩)
    (returned : Raw.step Raw.machine p root.budget {} (real x c) =
      ⟨.ret,.running,⟨x.caller,x.below,c.ticks+28⟩⟩) :
    ∃ out, run p g (n+1) (real x c) (active x s) = some out ∧ Valid x t out := by
  have data' : effectAt Raw.machine (HostLive.Machine.engine emptyObs) p g (active x s)
      (real x c).live.stack = _ := data
  refine ⟨.returned ⟨x.caller,x.below,c.ticks+28⟩ (back x t),?_,rfl,rfl,by change 27 < c.ticks+28; omega,?_,rfl⟩
  · rw [run]
    simp only [room,Bool.false_eq_true,if_false,data',returned]
    simp [real,embed]
  · have valid := within (p := p) (a := {}) now room (by rw [returned])
    rw [returned] at valid
    exact valid

#print axioms within
#print axioms atLimit
#print axioms step
#print axioms last
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Parser
