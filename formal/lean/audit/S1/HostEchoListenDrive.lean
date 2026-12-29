import HostEchoListenReplay

/-! For a checked path ending at its last charged tick, the initial
    step and driver allowances determine success exactly. A shorter
    allowance can only stop at a checked limit. -/
namespace Makoto.S1.HostReserve.VC.Package.Echo.Parent.Listen
open Schema Raw.Full HostLive
open HostLive.StaticFlow.CellStep.Mutex (independent)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

structure Trace where
  log : Log
  length : Nat
  state : Ctrl
  calls : Calls.State
  world : Effects.World
  value : Raw.Full.Value

def before (p : Schema.Program) (s : Memory) (c : Ctrl) (r : Trace) :=
  {r with log := record p s r.log c.live.stack,length := r.length+1}

def walk (p : Schema.Program) (f : Func) (cap : Raw.Budget) :
    Nat → Ctrl → Memory → Option Trace
  | 0,_,_ => none
  | n+1,c,s => do
    guard (StaticFlow.CellStep.Mutex.independent p c.live.stack && !spent Raw.machine cap c)
    let .ok d := effectAt Raw.machine driver p f s c.live.stack | none
    guard (driver.shape p f d.data)
    let e := Raw.step Raw.machine p cap d.advice c
    match e.status,d.result with
    | .running,none => return before p s c (← walk p f cap n e.state d.data)
    | .returned,some v =>
      guard (driver.finish p f d.data v)
      return ⟨record p s [] c.live.stack,1,e.state,d.data.host.calls,d.data.host.world,v⟩
    | _,_ => none

def MatchesRun (b : Raw.Budget) (fuel i : Nat) (stock : List Nat) (r : Trace) :
    HostBox.Result emptyObs → Prop
  | .rejected why .. => why = .limit ∧ (b.steps < r.state.ticks ∨ fuel < r.length)
  | .success out => r.state.ticks ≤ b.steps ∧ r.length ≤ fuel ∧ out.value = r.value ∧
    out.state = r.state ∧ out.choices.length = r.length ∧ out.memory.host.world = r.world ∧
    out.memory.host.calls = r.calls ∧
    out.memory.next = i ∧ out.memory.stock = stock

variable {p : Schema.Program} {f : Func} {cap b : Raw.Budget} {n i m : Nat}
    {c : Ctrl} {s : Memory} {r : Trace} {stock : List Nat} {a : Raw.Advice}

private theorem charge (ok : spent Raw.machine b c = false) (early : c.ticks ≤ b.steps)
    (same : spent Raw.machine cap c = false) (depth : b.depth = cap.depth) :
    Raw.step Raw.machine p b a c = Raw.step Raw.machine p cap a c ∧
    (Raw.step Raw.machine p b a c).state.ticks ≤ b.steps := by
  have keep (q : Ctrl) (op : Raw.Op) : Raw.act Raw.machine b q op = Raw.act Raw.machine cap q op := by
    cases op <;> try rfl
    simp only [Raw.act,depth]
  unfold Raw.step
  cases head : c.live.stack with
  | nil => exact ⟨rfl,early⟩
  | cons h tail =>
    cases h with
    | block w =>
      cases found : Raw.machine.fetch w with
      | none => simp only [Raw.dispatch,found,Raw.fetch]; exact ⟨trivial,early⟩
      | some pair =>
        simp only [spent,head,found,Option.isSome_some,Bool.true_and,decide_eq_false_iff_not] at ok same
        obtain ⟨stmt,next⟩ := pair
        simp only [Raw.dispatch,found,Raw.fetch]
        split
        · exact ⟨rfl,early⟩
        · simp only [if_neg (show ¬ c.ticks+1 > b.steps by omega),
            if_neg (show ¬ c.ticks+1 > cap.steps by omega),keep,(Raw.actionCost ..).2]
          exact ⟨trivial,by omega⟩
    | loop l phase first =>
      cases phase with
      | top =>
        simp only [spent,head,decide_eq_false_iff_not] at ok same
        simp only [Raw.dispatch,Raw.phaseStep,if_neg (show ¬ c.ticks+1 > b.steps by omega),
          if_neg (show ¬ c.ticks+1 > cap.steps by omega)]
        exact ⟨trivial,show c.ticks+1 ≤ b.steps by omega⟩
      | head =>
        simp only [Raw.dispatch,Raw.phaseStep]
        split <;> try exact ⟨trivial,early⟩
        split <;> exact ⟨trivial,early⟩
      | body => exact ⟨rfl,early⟩

private theorem limited (stop : spent Raw.machine b c = true)
    (ok : spent Raw.machine cap c = false) : b.steps < cap.steps := by
  unfold spent at stop ok
  split at stop <;> try contradiction
  · rename_i seen
    obtain ⟨some,low⟩ := Bool.and_eq_true_iff.mp stop
    simp only [seen,some,Bool.true_and] at ok
    simp only [decide_eq_true_eq,decide_eq_false_iff_not] at ok low
    omega
  · rename_i seen
    simp only [seen,decide_eq_true_eq,decide_eq_false_iff_not] at ok stop
    omega

private theorem prepend {out : HostBox.Result emptyObs} (ok : MatchesRun b m i stock r out)
    (d : Change) : MatchesRun b (m+1) i stock (before p s c r) (out.before d) := by
  cases out <;> simp_all [MatchesRun,before,Outcome.before]

theorem simulate (ok : walk p f cap n c s = some r) (paid : r.state.ticks = cap.steps)
    (rs : Tape) (matchLog : Matches r.log rs) (o : Heap.Oracle)
    (depth : b.depth = cap.depth) (early : c.ticks ≤ b.steps) :
    MatchesRun b m i stock r (drive Raw.machine (HostReserve.engine emptyObs o) p f b m c
      (load s rs i stock)) := by
  induction n generalizing c s r rs m with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨_,⟨plain,time⟩,ok⟩ := ok
    split at ok <;> try contradiction
    rename_i d run
    simp only [Option.bind_eq_some_iff,Calls.guarded] at ok
    obtain ⟨_,shape,ok⟩ := ok
    have valid : ∀ ts : Tape, (HostReserve.engine emptyObs o).shape p f (load d.data ts i stock) =
        true := fun _ => shape
    cases m with
    | zero =>
      have pos : 0 < r.length := by
        split at ok <;> try contradiction
        · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
          obtain ⟨_,_,rfl⟩ := ok; exact Nat.succ_pos _
        · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
          obtain ⟨_,_,rfl⟩ := ok; exact Nat.succ_pos _
      exact ⟨rfl,.inr pos⟩
    | succ m =>
      rw [drive]
      split
      · rename_i over
        exact ⟨rfl,.inl (paid.symm ▸ limited over time)⟩
      rename_i available
      obtain ⟨paidStep,bound⟩ := charge (a := d.advice) (p := p)
        (Bool.eq_false_iff.mpr available) early time depth
      split at ok <;> try contradiction
      · rename_i status result
        simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
        obtain ⟨r,later,rfl⟩ := ok
        obtain ⟨same,did⟩ := effect (xs := r.log) (i := i) (stock := stock) (o := o) plain run matchLog
        simp only [did,valid,if_true,paidStep,status,result]
        rw [paidStep] at bound
        exact prepend (ih later paid _ same bound) _
      · rename_i v status result
        simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at ok
        obtain ⟨_,finish,rfl⟩ := ok
        obtain ⟨_,did⟩ := effect (xs := []) (i := i) (stock := stock) (o := o) plain run matchLog
        have done : ∀ ts : Tape, (HostReserve.engine emptyObs o).finish p f
            (load d.data ts i stock) v = true := fun _ => finish
        simp only [did,valid,if_true,paidStep,status,result,done]
        rw [paidStep] at bound
        exact ⟨bound,Nat.succ_le_succ (Nat.zero_le _),rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms simulate
end Makoto.S1.HostReserve.VC.Package.Echo.Parent.Listen
