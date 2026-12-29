import HostCellPositiveProgram
import HostLeafLogic

/-! Compare one standalone parser control step with the same step
    above the suspended worker and closure. The offset in the real
    clock is charged before deciding whether another step is legal. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Parser
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

abbrev Cursor := Raw.Config Raw.Window
abbrev Frame := Raw.Frame Raw.Window

namespace Offset

variable (offset : Nat)
def embed (saved : List Frame) (c : Cursor) : Cursor :=
  ⟨c.live,saved,c.ticks+offset⟩

variable {p : Schema.Program} {b : Raw.Budget} {a : Raw.Advice} {c : Cursor}
    {saved : List Frame} {front : Frame}

private theorem action {op : Raw.Op}
    (go : (Raw.act Raw.machine b c op).status = .running)
    (still : (Raw.act Raw.machine b c op).state.saved = c.saved) :
    (Raw.act Raw.machine root.budget (embed offset saved c) op).status = .running ∧
      (Raw.act Raw.machine root.budget (embed offset saved c) op).state =
        embed offset saved (Raw.act Raw.machine b c op).state := by
  cases op <;> simp only [Raw.act,Raw.moving,Raw.stop,Raw.Config.set,embed] at go still ⊢
  case jump =>
    split at go
    · simp
    · contradiction
  case call =>
    split at go
    · contradiction
    · rename_i lt
      rw [if_neg lt] at still
      have bad := congrArg List.length still
      simp at bad
  case ret =>
    split at go
    · contradiction
    · rename_i eq
      rw [eq] at still
      have bad := congrArg List.length still
      simp at bad
  all_goals first | contradiction | exact ⟨trivial,trivial⟩

theorem advance (old : spent Raw.machine b c = false)
    (room : spent Raw.machine root.budget (embed offset saved c) = false)
    (go : (Raw.step Raw.machine p b a c).status = .running)
    (still : (Raw.step Raw.machine p b a c).state.saved = c.saved) :
    (Raw.step Raw.machine p root.budget a (embed offset saved c)).status = .running ∧
    (Raw.step Raw.machine p root.budget a (embed offset saved c)).state =
      embed offset saved (Raw.step Raw.machine p b a c).state := by
  simp only [Raw.step,embed] at go still ⊢
  cases top : c.live.stack with
  | nil => simp [top,Raw.dispatch,Raw.stop] at go
  | cons e tail =>
    simp only [spent,embed,top] at old room
    rw [top] at go still
    cases e with
    | loop l phase =>
      cases phase
      · have h : ¬ c.ticks+1 > b.steps := by simp at old; omega
        have r : ¬ c.ticks+offset+1 > root.budget.steps := by simp at room; omega
        simp [Raw.dispatch,Raw.phaseStep,h,r,Raw.moving,Raw.Config.set]
        omega
      · simp only [Raw.dispatch,Raw.phaseStep] at go ⊢
        split at go
        · contradiction
        · rename_i no
          rw [if_neg no]
          split <;> exact ⟨rfl,rfl⟩
      · exact ⟨rfl,rfl⟩
    | block x =>
      simp only [Raw.dispatch] at go still ⊢
      cases read : Raw.machine.fetch x with
      | none => exact ⟨rfl,rfl⟩
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        have h : ¬ c.ticks+1 > b.steps := by simp [read] at old; omega
        have r : ¬ c.ticks+offset+1 > root.budget.steps := by simp [read] at room; omega
        rw [read] at go still
        simp only [Raw.fetch,h,r,ite_false] at go still ⊢
        split at go
        · contradiction
        · rename_i no
          simp only [no] at still ⊢
          rw [Nat.add_right_comm c.ticks offset 1]
          exact action offset go still

theorem returning {w next : Raw.Window} {k : Raw.Spine Raw.Window} {x : Stmt}
    {arg : Option Schema.Operand}
    (top : c.live.stack = .block w::k) (found : Raw.machine.fetch w = some (x,next))
    (kind : x.kind = .Return arg)
    (room : spent Raw.machine root.budget (embed offset (front::saved) c) = false)
    (ordinary : c.live.unlock = false) :
    Raw.step Raw.machine p root.budget {} (embed offset (front::saved) c) =
      ⟨.ret,.running,⟨front,saved,c.ticks+offset+1⟩⟩ := by
  have h : ¬ c.ticks+offset+1 > root.budget.steps := by
    simp [spent,embed,top,found] at room
    omega
  simp [Raw.step,Raw.dispatch,embed,top,found,Raw.fetch,h,Raw.plan,kind,Raw.act,ordinary]

#print axioms advance
#print axioms returning
end Offset

def embed (saved : List Frame) (c : Cursor) : Cursor :=
  ⟨c.live,saved,c.ticks+27⟩

variable {p : Schema.Program} {b : Raw.Budget} {a : Raw.Advice} {c : Cursor}
    {saved : List Frame} {front : Frame}

theorem advance (old : spent Raw.machine b c = false)
    (room : spent Raw.machine root.budget (embed saved c) = false)
    (go : (Raw.step Raw.machine p b a c).status = .running)
    (still : (Raw.step Raw.machine p b a c).state.saved = c.saved) :
    (Raw.step Raw.machine p root.budget a (embed saved c)).status = .running ∧
    (Raw.step Raw.machine p root.budget a (embed saved c)).state =
      embed saved (Raw.step Raw.machine p b a c).state := Offset.advance 27 old room go still

theorem returning {w next : Raw.Window} {k : Raw.Spine Raw.Window} {x : Stmt}
    {arg : Option Schema.Operand}
    (top : c.live.stack = .block w::k) (found : Raw.machine.fetch w = some (x,next))
    (kind : x.kind = .Return arg)
    (room : spent Raw.machine root.budget (embed (front::saved) c) = false)
    (ordinary : c.live.unlock = false) :
    Raw.step Raw.machine p root.budget {} (embed (front::saved) c) =
      ⟨.ret,.running,⟨front,saved,c.ticks+28⟩⟩ := Offset.returning 27 top found kind room ordinary

#print axioms advance
#print axioms returning
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Parser
