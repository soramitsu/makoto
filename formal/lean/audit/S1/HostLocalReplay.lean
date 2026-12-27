import HostLocalReplayStep

/-! The finite checker replays the ordinary driver once. Every larger
    budget and every oracle sees the same active frames. A reduced time
    or fuel allowance can also terminate at the resource limit. -/
namespace Makoto.S1.HostLive.LocalReplay
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

structure Trace where
  frames : List Calls.Act
  value : Full.Value
  ticks : Nat

def prepend (a : Calls.Act) (t : Trace) := {t with frames := a :: t.frames}

def replay (p : Schema.Program) (f : Func) (b : Budget) :
    Nat → Config Window → Calls.State → Option Trace
  | 0,_,_ => none
  | n+1,c,s =>
    if !localAt p c.live.stack || (Machine.VC.markedAt machine p c.live.stack).isSome ||
        spent machine b c then none else
    match effectAt machine Calls.engine p f s c.live.stack with
    | .error _ => none
    | .ok d =>
      if !Calls.shape p d.data then none else
      let e := Raw.step machine p b d.advice c
      match e.status,d.result with
      | .running,none => (replay p f b n e.state d.data).map (prepend d.data.live)
      | .returned,some v =>
        if Calls.finish p d.data v then some ⟨[d.data.live],v,e.state.ticks⟩ else none
      | _,_ => none

variable {p : Schema.Program} {f : Func} {b b' : Budget} {n fuel : Nat}
  {s : Calls.State} {c : Config Window} {log : Trace} {obs : Machine.Obs}
  {w : Effects.World} {u : Calls.Oracle} {tape : Machine.Tape obs} {limit : Bool}

def Agrees (u : Calls.Oracle) (w : Effects.World) (tape : Machine.Tape obs)
    (log : Trace) (out : Answer Window (Machine.Memory obs) Full.Value) : Prop :=
  out.history.map (·.calls.live) = log.frames ∧ out.value = log.value ∧
  out.state.ticks = log.ticks ∧ out.memory.calls.input = u ∧
  out.memory.world = w ∧ out.memory.tape = tape

def Accept (u : Calls.Oracle) (w : Effects.World) (tape : Machine.Tape obs)
    (limit : Bool) (log : Trace) : Machine.Result Window obs → Prop
  | .rejected why .. => why = .limit ∧ limit = true
  | .success out => Agrees u w tape log out

private theorem before {result : Machine.Result Window obs} {d : Machine.Change obs}
    (ok : Accept u w tape limit log result) :
    Accept u w tape limit (prepend d.data.calls.live log) (result.before d) := by
  cases result with
  | rejected => exact ok
  | success out =>
    obtain ⟨record,rest⟩ := ok
    exact ⟨congrArg (List.cons d.data.calls.live) record,rest⟩

private theorem enough (room : spent machine b c = false) (larger : b.steps ≤ b'.steps) :
    spent machine b' c = false := by
  cases h : c.live.stack with
  | nil => simp [spent,h]
  | cons x tail =>
    cases x with
    | loop l phase flag =>
      cases phase <;> simp [spent,h] at room ⊢
      omega
    | block x =>
      cases test : machine.fetch x <;> simp [spent,h,test] at room ⊢
      omega

theorem simulate (ok : replay p f b n c s = some log) (r : Nat)
    (depth : b.depth ≤ b'.depth)
    (time : limit = false → b.steps ≤ b'.steps ∧ n ≤ fuel)
    (u : Calls.Oracle) (w : Effects.World) (tape : Machine.Tape obs) :
    Accept u w tape limit log
      (drive machine (Machine.engine obs) p f b' fuel c ⟨liftState s u r,w,tape⟩) := by
  induction n generalizing c s fuel log with
  | zero => contradiction
  | succ n ih =>
    rw [replay] at ok
    split at ok <;> try contradiction
    rename_i tests
    simp only [Bool.or_eq_true,not_or,Bool.not_eq_true,Bool.not_eq_true',
      Option.isSome_eq_false_iff] at tests
    obtain ⟨⟨allowed',unmarked'⟩,room⟩ := tests
    have allowed : localAt p c.live.stack = true := by simpa using allowed'
    have unmarked := Option.isNone_iff_eq_none.mp unmarked'
    cases fuel with
    | zero =>
      have short : limit = true := by
        cases limit with
        | true => rfl
        | false => have := time rfl; omega
      exact ⟨rfl,short⟩
    | succ fuel =>
      rw [drive]
      split
      · rename_i stop
        have short : limit = true := by
          cases limit with
          | true => rfl
          | false =>
            have miss := enough room (time rfl).1
            rw [miss] at stop
            contradiction
        exact ⟨rfl,short⟩
      · rename_i live
        have unspent := Bool.eq_false_iff.mpr live
        split at ok <;> try contradiction
        rename_i d did
        split at ok <;> try contradiction
        rename_i pass
        have typed : Calls.shape p d.data = true := by simpa using pass
        let m : Machine.Memory obs := ⟨liftState d.data u r,w,tape⟩
        have act : effectAt machine (Machine.engine obs) p f ⟨liftState s u r,w,tape⟩ c.live.stack =
            .ok ⟨m,d.advice,d.result⟩ := by
          rw [Machine.unchanged _ (Machine.VC.unmarked unmarked),effect allowed did u r]
          rfl
        have shape : (Machine.engine obs).shape p f m = true := typed
        rw [act]
        dsimp only at ok ⊢
        rw [if_pos shape]
        split at ok <;> try contradiction
        · rename_i run none
          obtain ⟨later,continued,rfl⟩ := Option.map_eq_some_iff.mp ok
          rw [control allowed room unspent depth (.inl run),run,none]
          exact before (ih continued (fuel := fuel) fun h => ⟨(time h).1,Nat.le_of_succ_le_succ (time h).2⟩)
        · rename_i v done returned
          split at ok <;> try contradiction
          rename_i finished
          cases ok
          have last : (Machine.engine obs).finish p f m v = true := finished
          rw [control allowed room unspent depth (.inr done),done,returned]
          dsimp only
          rw [if_pos last]
          exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms simulate
end Makoto.S1.HostLive.LocalReplay
