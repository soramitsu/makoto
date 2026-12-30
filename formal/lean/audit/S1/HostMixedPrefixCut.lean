import HostMixedReplayCover

/-! A recorded entry only describes a return or constructor. Before
    either event, a call at the depth limit can already end the run.
    Distinguish such an effect from using up the search allowance. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Front
open Entry.Transcript (record ask agrees unused output)
variable {p : Schema.Program} {obs : Machine.Obs} {f : Schema.Func}
    {b u : Raw.Budget} {c : Raw.Config Raw.Window} {s : HostBox.Memory obs}
    {o : Heap.Oracle} {cap n : Nat}

inductive Scope where
  | unknown
  | bounded
  | terminal
  deriving DecidableEq

def Scope.covers (cap n : Nat) : Scope → Prop
  | .unknown => False
  | .bounded => n ≤ cap
  | .terminal => True

theorem previous {mode : Scope} (h : mode.covers (cap+1) (n+1)) :
    mode.covers cap n := by
  cases mode with
  | unknown => exact h
  | bounded => exact Nat.le_of_succ_le_succ h
  | terminal => trivial

def scan (p : Schema.Program) (f : Schema.Func) (b : Raw.Budget) (o : Heap.Oracle) :
    Nat → Raw.Config Raw.Window → HostBox.Memory obs → Scope
  | 0,_,_ => .bounded
  | k+1,c,s =>
    if Mutex.independent p c.live.stack && !spent Raw.machine b c then
      match effectAt Raw.machine (engine obs o) p f s c.live.stack with
      | .error .limit => .terminal
      | .ok d =>
        if (engine obs o).shape p f d.data then
          let e := Raw.step Raw.machine p b d.advice c
          match e.status,d.result with
          | .running,none => scan p f b o k e.state d.data
          | _,_ => .unknown
        else .unknown
      | _ => .unknown
    else .unknown

theorem limited (ok : (scan p f b o cap c s).covers cap n)
    (depth : u.depth = b.depth) (other : Heap.Oracle) (i : Nat) (stock : List Nat) :
    ∃ site ticks, drive Raw.machine (engine obs other) p f u n c
      (Entry.Transcript.replace s s.host.tape i stock) = .rejected .limit site ticks := by
  induction cap generalizing c s n with
  | zero =>
    have zero : n ≤ 0 := ok
    rw [Nat.eq_zero_of_le_zero zero]
    exact ⟨_,_,rfl⟩
  | succ cap ih =>
    cases n with
    | zero => exact ⟨_,_,rfl⟩
    | succ n =>
      rw [drive]
      cases room : spent Raw.machine u c with
      | true => exact ⟨_,_,rfl⟩
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        rw [scan] at ok
        split at ok
        · rename_i ready
          simp only [Bool.and_eq_true,Bool.not_eq_true'] at ready
          have sameStep (advice : Raw.Advice) :
              Raw.step Raw.machine p u advice c = Raw.step Raw.machine p b advice c := by
            rcases Nat.le_total u.steps b.steps with le|le
            · exact StepBudget.same le depth room
            · exact (StepBudget.same le depth.symm ready.2).symm
          have answer : agrees s.host.tape (record s (ask p s c.live.stack)) := by
            cases ask p s c.live.stack
            · trivial
            · exact ⟨rfl,trivial⟩
          have run := Entry.Transcript.effect (s := s) (f := f) ready.1 answer i stock o other
          split at ok
          · rename_i fail
            rw [fail] at run
            rw [run]
            exact ⟨_,_,rfl⟩
          · rename_i d ran
            rw [ran] at run
            split at ok
            · rename_i shape
              have typed (rs : Machine.Tape obs) :
                  (engine obs other).shape p f (Entry.Transcript.replace d.data rs i stock) = true := shape
              dsimp only at ok
              split at ok
              · rename_i running result
                have eq := Entry.Transcript.effect (s := s) (f := f) ready.1 answer s.next s.stock o o
                rw [show Entry.Transcript.replace s s.host.tape s.next s.stock = s by rfl,ran] at eq
                have tape := congrArg (fun z : HostBox.Change obs => z.data.host.tape)
                  (Except.ok.inj eq)
                change d.data.host.tape = unused s.host.tape (record s (ask p s c.live.stack)) at tape
                obtain ⟨site,ticks,done⟩ := ih (previous ok)
                refine ⟨site,ticks,?_⟩
                simp only [run,output,typed,ite_true,sameStep,running,result,← tape,done]
                rfl
              · exact False.elim ok
            · exact False.elim ok
          · exact False.elim ok
        · exact False.elim ok

#print axioms previous
#print axioms limited
end Front
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling
