import HostReserveRun

/-! A local condition sees the active frames, host world and allocator
    cursor and stock. It sees one host choice and one allocation bit.
    Neither unconsumed stream is available to the postcondition. -/
namespace Makoto.S1.HostReserve.VC
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {C : Type} {obs : Obs} {p : Schema.Program} {f : Func} {k : StmtKind}
  {b : Raw.Budget} {n : Nat} {cur : Raw.Cursor C} {c : Raw.Config C}

structure State where
  calls : Calls.State
  world : Effects.World
  next : Nat
  stock : List Nat

abbrev Change := Reply State Raw.Full.Value
abbrev Action (obs : Obs) := Oracle → Machine.Tape obs → X (HostBox.Change obs)

def snapshot (m : HostBox.Memory obs) : State :=
  ⟨m.host.calls,m.host.world,m.next,m.stock⟩

def attach (s : State) (rs : Machine.Tape obs) : HostBox.Memory obs :=
  ⟨⟨s.calls,s.world,rs⟩,s.next,s.stock⟩

def strip : X (HostBox.Change obs) → X Change
  | .error why => .error why
  | .ok a => .ok ⟨snapshot a.data,a.advice,a.result⟩

def fill (rs : Machine.Tape obs) : X Change → X (HostBox.Change obs)
  | .error why => .error why
  | .ok d => .ok ⟨attach d.data rs,d.advice,d.result⟩

def nextAt (s : State) : X Change → Nat
  | .error _ => s.next+1
  | .ok d => d.data.next

def select (act : Action obs) (grant : Bool) (x : Machine.Choice obs) :=
  strip (act (fun _ => grant) (fun _ => x))

/-- Reusing the current choices suffices to reconstruct the visible
    effect. Its unused suffix can be chosen freely. An unconsumed
    allocation decision may also be changed. -/
def Local (s : State) (act : Action obs) : Prop :=
  ∀ o rs,
    let d := strip (act o rs)
    select act (o s.next) (rs 0) = d ∧
    ∀ (u : Oracle) (tail : Machine.Tape obs),
      (s.next < nextAt s d → u s.next = o s.next) → ∃ t, act u t = fill tail d

variable {s : State}

theorem ordinary (s : State) (e : X Calls.Change) :
    Local s (fun _ rs => HostBox.ordinary (attach s rs)
      (Machine.ordinary (attach s rs).host e) : Action obs) := by
  intro o rs
  cases e <;> exact ⟨rfl,fun _ tail _ => ⟨tail,rfl⟩⟩

theorem host (s : State) (p : Schema.Program) (k : StmtKind) :
    Local s (fun _ rs => HostBox.ordinary (attach s rs)
      (Machine.perform p (attach s rs).host k) : Action obs) := by
  by_cases marked : Machine.marked p k = true
  · intro o rs
    simp only [select,Machine.perform,marked,ite_true,attach]
    cases read : Machine.check p s.calls k with
    | none => exact ⟨rfl,fun _ tail _ => ⟨tail,rfl⟩⟩
    | some pair =>
      obtain ⟨g,a⟩ := pair
      obtain ⟨t,w,done⟩ := Machine.admitted read rs s.world
      simp only [done]
      refine ⟨rfl,fun _ tail _ => ?_⟩
      obtain ⟨tape,head,rest⟩ := Machine.extend (rs 0 a).property tail
      exact ⟨tape,by rw [head,done]; simp only [rest]; rfl⟩
  · simp only [Machine.perform,if_neg marked]
    exact ordinary s (Calls.perform p s.calls k)

end Makoto.S1.HostReserve.VC
