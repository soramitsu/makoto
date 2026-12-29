import HostCapacityControl
import HostCapacityEffect

/-! Transport safety at one sufficient stack depth to every positive
    depth and any byte input oracle on programs without byte reads.
    At a smaller depth the second run may stop early at a call. -/
namespace Makoto.S1.HostLive.StaticFlow.Capacity
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {slots : List Nat} {f : Func} {obs : Machine.Obs}
  {b u : Raw.Budget} {root : Origin} {c : Raw.Config Window}
  {m m' : Calls.State} {w : Effects.World} {rs : Machine.Tape obs} {n : Nat}

def SafeEnd : Machine.Result Window obs → Prop
  | .success _ => True
  | .rejected why .. => why = .limit

theorem prepend (d : Machine.Change obs) (r : Machine.Result Window obs) :
    SafeEnd (r.before d) ↔ SafeEnd r := by cases r <;> exact Iff.rfl

theorem checked {d : Machine.Change obs} (selected : selection p slots = true)
    (inv : Inv slots.contains root p b c m)
    (fresh : Full.spent machine b c = false)
    (ran : effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩ c.live.stack = .ok d) :
    Ends slots.contains root p b c d := by
  have now := advance (f := f) (closedCalls selected) inv fresh w rs
  rw [ran] at now
  exact now

theorem notDepth {d : Machine.Change obs} (endAt : Ends slots.contains root p b c d) :
    (Raw.step machine p b d.advice c).status ≠ .abort .depth := by
  rcases endAt.2 with ⟨go,_⟩ | ⟨go,_⟩ <;> simp [go]

theorem progressed (selected : selection p slots = true)
    (inv : Inv slots.contains root p b c m) (ceil : Ceiling.valid machine p b.depth c)
    (fresh : Full.spent machine b c = false)
    (safe : SafeEnd (drive machine (Machine.engine obs) p f b (n+1) c ⟨m,w,rs⟩)) :
    ∃ d, effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩ c.live.stack = .ok d := by
  cases ran : effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩ c.live.stack with
  | ok d => exact ⟨d,rfl⟩
  | error why =>
    have now := advance (f := f) (closedCalls selected) inv fresh w rs
    rw [ran] at now
    simp only [drive,fresh,Bool.false_eq_true,if_false,ran,SafeEnd] at safe
    rcases now with named | ⟨_,none,call⟩
    · exact (named.2.2 safe).elim
    · exact ((Ceiling.stepOK (b := b) ceil {}).1 (depthAbort selected inv call fresh none)).elim

def Tracks (p : Schema.Program) :=
  ∀ {f : Func} {obs : Machine.Obs} {w : Effects.World} {rs : Machine.Tape obs}
    {stack : Raw.Spine Window} {m m' : Calls.State} {d : Machine.Change obs}, Same m m' →
    effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩ stack = .ok d →
    effectAt machine (Machine.engine obs) p f ⟨m',w,rs⟩ stack = .error .limit ∨
      ∃ d', effectAt machine (Machine.engine obs) p f ⟨m',w,rs⟩ stack = .ok d' ∧
        d.advice = d'.advice ∧ d.result = d'.result ∧ d.data.world = d'.data.world ∧
        d.data.tape = d'.data.tape ∧ Same d.data.calls d'.data.calls

theorem transport (selected : selection p slots = true) (track : Tracks p)
    (steps : b.steps = u.steps) (ceil : Ceiling.valid machine p b.depth c)
    (inv : Inv slots.contains root p b c m) (inv' : Inv slots.contains root p u c m')
    (same : Same m m')
    (safe : SafeEnd (drive machine (Machine.engine obs) p f b n c ⟨m,w,rs⟩)) :
    SafeEnd (drive machine (Machine.engine obs) p f u n c ⟨m',w,rs⟩) := by
  induction n generalizing m m' c w rs with
  | zero => exact rfl
  | succ n ih =>
    cases fresh : Full.spent machine b c with
    | true =>
      rw [drive,← sameSpent steps,fresh]
      exact rfl
    | false =>
      obtain ⟨d,ran⟩ := progressed selected inv ceil fresh safe
      have fresh' := (sameSpent (cur := machine) (c := c) steps).symm.trans fresh
      rcases track same ran with stopped | ⟨d',ran',a,v,world,tape,next⟩
      · simp only [drive,fresh',Bool.false_eq_true,if_false,stopped,SafeEnd]
      have old := checked selected inv fresh ran
      have new := checked selected inv' fresh' ran'
      have ctrl := sameStep (a := d.advice) steps (notDepth old) (by rw [a]; exact notDepth new)
      have shape : (Machine.engine obs).shape p f d.data = true := old.1
      have shape' : (Machine.engine obs).shape p f d'.data = true := new.1
      rcases new.2 with ⟨go,out,active⟩ | ⟨done,value,out,finish,_⟩
      · rcases old.2 with ⟨go₀,out₀,active₀⟩ | ⟨_,x,out₀,_⟩
        · simp only [drive,fresh,Bool.false_eq_true,if_false,ran,shape,if_true,go₀,out₀,prepend] at safe
          simp only [drive,fresh',Bool.false_eq_true,if_false,ran',shape',if_true,go,out,prepend]
          have cap := (Ceiling.stepOK (b := b) ceil d.advice).2
          rw [ctrl,a] at active₀ cap safe
          change SafeEnd (drive machine (Machine.engine obs) p f b n _
            ⟨d.data.calls,d.data.world,d.data.tape⟩) at safe
          rw [world,tape] at safe
          exact ih cap active₀ active next safe
        · rw [v,out] at out₀
          contradiction
      · have good : (Machine.engine obs).finish p f d'.data value = true := finish
        simp only [drive,fresh',Bool.false_eq_true,if_false,ran',shape',if_true,done,out,good,SafeEnd]

#print axioms transport
end Makoto.S1.HostLive.StaticFlow.Capacity
