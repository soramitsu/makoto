import HostLocalReplay

/-! Entry with a first ordinary call. Depth one must stop on that call.
    At depth two and above, transfer a successful trace to every run. -/
namespace Makoto.S1.HostLive.LocalReplay
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def firstStops (p : Schema.Program) (s : Calls.State) : Spine Window → Bool
  | .block x :: _ =>
    match machine.fetch x with
    | some (⟨.Call dst (.Fn i) args ghosts,_,_⟩,_) =>
      let k := StmtKind.Call dst (.Fn i) args ghosts
      !Machine.marked p k && plain p k &&
        match Calls.perform p s k with
        | .error .limit => true
        | _ => false
    | _ => false
  | _ => false

variable {p : Schema.Program} {f : Func} {s : Calls.State} {t : Store}
  {b : Budget} {i n fuel steps : Nat} {c : Config Window} {log : Trace}
  {obs : Machine.Obs} {limit : Bool} {args : List Full.Value}

private theorem denied {dst : Option Nat} {j : Nat} {ys : List Arg} {gs : List Spec}
    (localCall : plain p (.Call dst (.Fn j) ys gs) = true)
    (stopped : Calls.perform p s (.Call dst (.Fn j) ys gs) = .error .limit)
    (input : Calls.Oracle) :
    Calls.perform p {s with input} (.Call dst (.Fn j) ys gs) = .error .limit := by
  simp only [plain,Option.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    Option.isNone_iff_eq_none] at localCall
  obtain ⟨g,idx,⟨op,out⟩,read⟩ := localCall
  have base (a : Calls.State) :
      Calls.reach p a dst j ys gs = Calls.call p a dst j ys gs := by
    simp only [Calls.reach,idx,must,bind,Except.bind,op,out,read,Bool.false_eq_true,ite_false]
  simp only [Calls.perform,base,Calls.call,bindError,mustError,reqError,mustOk,reqOk,pureError] at stopped ⊢
  exact stopped

private theorem shallow (stop : firstStops p s c.live.stack = true)
    (input : Calls.Oracle) (w : Effects.World) (tape : Machine.Tape obs) :
    Accept input w tape true log
      (drive machine (Machine.engine obs) p f b fuel c ⟨{s with input},w,tape⟩) := by
  cases fuel with
  | zero => exact ⟨rfl,rfl⟩
  | succ fuel =>
    rw [drive]
    split
    · exact ⟨rfl,rfl⟩
    · unfold firstStops at stop
      split at stop <;> try contradiction
      rename_i x tail stack
      split at stop <;> try contradiction
      rename_i dst j ys gs site sp next fetchAt
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at stop
      obtain ⟨⟨marker,allowed⟩,stop⟩ := stop
      split at stop <;> try contradiction
      rename_i stopped
      simp only [stack,effectAt,fetchAt]
      have acted : (Machine.engine obs).perform p f ⟨{s with input},w,tape⟩
          (.Call dst (.Fn j) ys gs) = .error .limit := by
        change Machine.perform p ⟨{s with input},w,tape⟩ _ = _
        simp only [Machine.perform,marker,Bool.false_eq_true,ite_false,denied allowed stopped input]
        rfl
      rw [acted]
      exact ⟨rfl,rfl⟩

def entry (p : Schema.Program) (i : Nat) (args : List Full.Value)
    (steps fuel : Nat) : Option Trace := do
  let f ← p.fns[i]?
  let c ← beginAt machine p i
  let t ← Calls.prepare p f args
  guard (firstStops p (Calls.boot f i t ⟨0,1⟩) c.live.stack)
  replay p f ⟨steps,2⟩ fuel c (Calls.boot f i t ⟨steps,2⟩)

structure Checked (p : Schema.Program) (i : Nat) (f : Func) (args : List Full.Value)
    (steps fuel : Nat) (log : Trace) (c : Config Window) (t : Store) : Prop where
  fn : p.fns[i]? = some f
  start : beginAt machine p i = some c
  prepare : Calls.prepare p f args = some t
  short : firstStops p (Calls.boot f i t ⟨0,1⟩) c.live.stack = true
  exactRun : replay p f ⟨steps,2⟩ fuel c (Calls.boot f i t ⟨steps,2⟩) = some log

theorem checked (ok : entry p i args steps fuel = some log) :
    ∃ f c t, Checked p i f args steps fuel log c t := by
  simp only [entry,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨f,idx,c,start,t,prep,_,stop,trace⟩ := ok
  exact ⟨f,c,t,idx,start,prep,stop,trace⟩

theorem checkedRun (test : Checked p i f args steps fuel log c t) (depth : 0 < b.depth)
    (time : limit = false → 2 ≤ b.depth ∧ steps ≤ b.steps ∧ fuel ≤ n)
    (input : Calls.Oracle) (w : Effects.World) (tape : Machine.Tape obs) :
    Accept input w tape limit log
      (drive machine (Machine.engine obs) p f b n c ⟨Calls.boot f i t b input,w,tape⟩) := by
  by_cases tall : 2 ≤ b.depth
  · have lifted : liftState (Calls.boot f i t ⟨steps,2⟩) input (b.depth-2) = Calls.boot f i t b input := by
      simp only [liftState,Calls.boot]
      rw [show 2 - 1 + (b.depth - 2) = b.depth - 1 by omega]
    rw [← lifted]
    exact simulate test.exactRun _ tall (fun h => (time h).2) _ _ _
  · have cut : limit = true := by
      cases limit with
      | true => rfl
      | false => exact False.elim (tall (time rfl).1)
    have same : Calls.boot f i t b input = {Calls.boot f i t ⟨0,1⟩ with input} := by
      simp only [Calls.boot]
      rw [show b.depth - 1 = 0 by omega]
    rw [cut,same]
    exact shallow test.short input w tape

def startMemory (f : Func) (i : Nat) (t : Store) (b : Budget)
    (input : Calls.Oracle) (w : Effects.World) (tape : Machine.Tape obs) : Machine.Memory obs :=
  ⟨Calls.boot f i t b input,w,tape⟩

theorem actual (test : Checked p i f args steps fuel log c t)
    (time : 2 ≤ b.depth ∧ steps ≤ b.steps ∧ fuel ≤ n)
    (input : Calls.Oracle) (w : Effects.World) (tape : Machine.Tape obs) :
    ∃ out, drive machine (Machine.engine obs) p f b n c (startMemory f i t b input w tape) =
        .success out ∧
      Full.Correct machine (Machine.engine obs) p f b c (startMemory f i t b input w tape) out ∧
      Agrees input w tape log out := by
  have ok := checkedRun (b := b) (n := n) (limit := false) test (by omega) (fun _ => time) input w tape
  unfold startMemory
  cases ran : drive machine (Machine.engine obs) p f b n c ⟨Calls.boot f i t b input,w,tape⟩ with
  | rejected => rw [ran] at ok; cases ok.2
  | success out =>
    rw [ran] at ok
    have distinct := Calls.bootFirst (fid := i) (b := b) (input := input) test.prepare
    exact ⟨out,rfl,Machine.correct (distinct.1.symm ▸ distinct.2) ran,ok⟩

theorem satisfies (test : Checked p i f args steps fuel log c t) (depth : 0 < b.depth)
    (time : limit = false → 2 ≤ b.depth ∧ steps ≤ b.steps ∧ fuel ≤ n)
    (input : Calls.Oracle) (obs : Machine.Obs) (w : Effects.World) :
    Machine.VC.satisfies p i args input obs w b n limit
      (fun _ _ endState m v x => endState.ticks = log.ticks ∧ x = log.value ∧
        m.input = input ∧ v = w) := by
  refine ⟨depth,f,c,t,test.fn,test.start,test.prepare,?_⟩
  intro tape
  have ok := checkedRun test depth time input w tape
  dsimp only
  split
  · rename_i ran
    rw [ran] at ok
    exact ok
  · rename_i out ran
    rw [ran] at ok
    obtain ⟨_,val,ticks,inputOK,same,_⟩ := ok
    have distinct := Calls.bootFirst (fid := i) (b := b) (input := input) test.prepare
    exact ⟨Machine.correct (distinct.1.symm ▸ distinct.2) ran,ticks,val,inputOK,same⟩

#print axioms actual
#print axioms satisfies
#print axioms checked
#print axioms checkedRun
end Makoto.S1.HostLive.LocalReplay
