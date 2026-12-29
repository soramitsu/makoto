import HostCellEntryQuery

/-! The recorder accepts only an independently checked
    return or the first decoded constructor. A step that might consult
    the allocator cannot be recorded by this rule. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Transcript

variable {rs : Machine.Tape obs} {i : Nat} {stock : List Nat}
    {stack : Raw.Spine Raw.Window} {d : HostBox.Change obs}

structure Report (obs : Machine.Obs) where
  log : Log
  length : Nat
  ctrl : Raw.Config Raw.Window
  memory : HostBox.Memory obs
  result : Option Raw.Full.Value

def prepend (ys : Log) (r : Report obs) : Report obs :=
  {r with log := ys ++ r.log, length := r.length+1}

def scan (p : Schema.Program) (f : Func) (b : Raw.Budget) (o : Heap.Oracle) :
    Nat → Raw.Config Raw.Window → HostBox.Memory obs → Option (Report obs)
  | 0,_,_ => none
  | n+1,c,s => do
    guard (Mutex.independent p c.live.stack && decide (c.ticks < b.steps))
    let ys := record s (ask p s c.live.stack)
    match effectAt Raw.machine (engine obs o) p f s c.live.stack with
    | .error .invalid =>
      let _ ← make p b (⟨c,s,fun _ => none⟩ : Node obs)
      guard ys.isEmpty
      return ⟨[],1,c,s,none⟩
    | .error _ => none
    | .ok d =>
      guard ((engine obs o).shape p f d.data)
      let e := Raw.step Raw.machine p b d.advice c
      match e.status,d.result with
      | .returned,some v =>
        guard ((engine obs o).finish p f d.data v)
        return ⟨ys,1,e.state,d.data,some v⟩
      | .running,none => return prepend ys (← scan p f b o n e.state d.data)
      | _,_ => none

abbrev Run (obs : Machine.Obs) :=
  Outcome Raw.Window (HostBox.Memory obs) Raw.Full.Value Raw.Full.Fault

def view : Run obs → Option (Raw.Config Raw.Window × HostBox.Memory obs × Raw.Full.Value)
  | .success out => some (out.state,out.memory,out.value)
  | .rejected .. => none

theorem viewBefore (out : Run obs) (d : HostBox.Change obs) : view (out.before d) = view out := by
  cases out <;> rfl

def Matches (r : Report obs) (rs : Machine.Tape obs) (i : Nat) (stock : List Nat)
    (attempt : Option (Node obs)) (out : Run obs) : Prop :=
  let s := replace r.memory (unused rs r.log) i stock
  match r.result with
  | some v => attempt = none ∧ view out = some (r.ctrl,s,v)
  | none => attempt = some ⟨r.ctrl,s,fun _ => none⟩ ∧
    out = .rejected .invalid (Raw.Full.place Raw.machine r.ctrl.live.stack) (r.ctrl.ticks+1)

def Cut (attempt : Option (Node obs)) (out : Run obs) : Prop :=
  attempt = none ∧ ∃ j ticks, out = .rejected .limit j ticks

def Verdict (r : Report obs) (rs : Machine.Tape obs) (i : Nat) (stock : List Nat) (k : Nat)
    (attempt : Option (Node obs)) (out : Run obs) : Prop :=
  if k < r.length then Cut attempt out else Matches r rs i stock attempt out

variable {r : Report obs} {out : Run obs} {attempt : Option (Node obs)} {ys : Log}

theorem previous (eq : unused rs (ys ++ r.log) = unused (unused rs ys) r.log)
    (h : Verdict r (unused rs ys) i stock k attempt out) (d : HostBox.Change obs) :
    Verdict (prepend ys r) rs i stock (k+1) attempt (out.before d) := by
  simp only [Verdict,prepend,Nat.succ_lt_succ_iff] at h ⊢
  split at h
  · rename_i lt
    rw [if_pos lt]
    obtain ⟨miss,j,clock,rfl⟩ := h
    exact ⟨miss,j,clock,rfl⟩
  · rename_i le
    rw [if_neg le]
    simp only [Matches,eq] at h ⊢
    cases ret : r.result with
    | none =>
      rw [ret] at h
      exact ⟨h.1,by rw [h.2];rfl⟩
    | some v =>
      rw [ret] at h
      exact ⟨h.1,by rw [viewBefore]; exact h.2⟩

#print axioms previous

end Transcript

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
