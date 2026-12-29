import HostCellJoinedPath
import HostTimeAllowance

/-! Begin in the ordinary parent. Switch at the live mutex
    instruction, retaining its complete data and control state.
    Unexpected engine responses are observable as refusal. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision Race
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

abbrev Ctrl := Raw.Config Raw.Window
abbrev World := HostReserve.VC.Package.Echo.Parent.Memory

inductive Phase where
  | core (c : Ctrl) (s : World)
  | jobs (t : Choices.State)
  | refused

def next (p : Schema.Program) (f : Func) (o : Heap.Oracle) (c : Ctrl) (s : World) : Phase :=
  if spent Raw.machine root.budget c then .refused
  else match effectAt Raw.machine (Mutex.generic o) p f s c.live.stack with
  | .error .invalid =>
    if atMutex c s then .jobs (.running (Mutex.initial ⟨c,s,fun _ => none⟩)) else .refused
  | .ok d =>
    let e := Raw.step Raw.machine p root.budget d.advice c
    if (Mutex.generic o).shape p f d.data && decide (e.status = .running) && d.result.isNone
    then .core e.state d.data else .refused
  | .error _ => .refused

inductive Step (p : Schema.Program) (f : Func) (o : Heap.Oracle) (tape : Race.Tape) :
    Phase → Phase → Prop where
  | core {c s} : Step p f o tape (.core c s) (next p f o c s)
  | jobs {x y} : Tasks.Step (Race.system p tape o) x y → Step p f o tape (.jobs x) (.jobs y)

variable {p : Schema.Program} {o : Heap.Oracle} {f : Func} {tape : Race.Tape}
    {c y : Ctrl} {s u : World} {n : Nat} {result : Phase}

theorem advance (h : Finishes (Step p f o tape) result n (next p f o c s)) :
    Finishes (Step p f o tape) result (n+1) (.core c s) := by
  refine .move ⟨_,.core⟩ ?_
  intro _ go
  cases go
  exact h

theorem ordinary {k : Nat}
    (live : Live Raw.machine (Mutex.generic o) p f root.budget k c s y u)
    (room : y.ticks < root.budget.steps)
    (tape : Race.Tape) :
    c.ticks < root.budget.steps ∧
    Path (Step p f o tape) (.core c s) k (.core y u) ∧
    ∀ n result, Finishes (Step p f o tape) result n (.core y u) →
      Finishes (Step p f o tape) result (n+k) (.core c s) := by
  induction live with
  | here => exact ⟨room,.here,fun _ _ after => after⟩
  | @more k c z s t d go _ ih =>
    obtain ⟨early,path,back⟩ := ih room
    have available := Nat.lt_of_le_of_lt (Sequence.later _) early
    have free : spent Raw.machine root.budget c = false := by
      unfold spent
      split <;> simp [available]
    obtain ⟨data,shape,status,blank⟩ := go
    have ran : next p f o c s = .core (Raw.step Raw.machine p root.budget d.advice c).state d.data := by
      simp [next,free,data,shape,status,blank]
    refine ⟨available,prepend ?_ path,fun n target after => advance ?_⟩
    · rw [← ran]; exact .core
    · rw [ran]; exact back n target after

#print axioms ordinary

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
