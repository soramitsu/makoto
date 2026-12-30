import HostFuelBound
import HostLockWindows

/-! Locate the first terminal answer of every long enough cooperative run.
    The preceding live state has an exact selector history. A return or
    Core fault adds two decisions. A rejected operation or deadlock keeps
    the live prefix and the explanation at the actual final instruction. -/
namespace Makoto.S1.Cooperative.Network.Registry.Fuel
open Schema Simulation
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {C V : Type} [DecidableEq V] {cur : Raw.Cursor C} {p : Schema.Program}
    {b : Raw.Budget} {c : Codes V} {fid : Nat} {seed : Seed}
    {xs : List (Answer V)} {bs : List UInt8} {depth : Nat}

private theorem two {m : Model C V} {s t u : Tasks.State (Job C V) (Response V) Raw.Trap}
    (left : Tasks.Step m s t) (right : Tasks.Step m t u) :
    ∃ a d, Tasks.Selection.Terminal.Replay m s [a,d] u := by
  obtain ⟨a,valid,step⟩ := Tasks.Selection.Terminal.tick.mp left
  obtain ⟨d,allowed,move⟩ := Tasks.Selection.Terminal.tick.mp right
  exact ⟨a,d,Tasks.Selection.Terminal.cons.mpr ⟨valid,_,step,
    Tasks.Selection.Terminal.cons.mpr ⟨allowed,_,move,Tasks.Selection.Terminal.empty.mpr rfl⟩⟩⟩

def Final (z : System C V) : Tasks.State (Job C V) (Response V) Raw.Trap → Prop
  | .running _ => False
  | .exit r => ∃ v, z.pool.stop = .returned v ∧ r = .inr v
  | .fault e => z.pool.stop = .fault e

private theorem closing {x : System C V} {t : Table C V} {q : Raw.Config C} {a : Answer V}
    (same : Matches x t) (hit : x.stack x.pool.current.id = some q) (live : x.pool.stop = .live)
    (halt : (tick cur p b c x a).pool.stop ≠ .live) :
    let z := tick cur p b c x a
    z.pool.stop = .invalid ∨ z.pool.stop = .deadlock ∨
      ∃ d e r, Tasks.Selection.Terminal.Replay (model cur p b) (.running t) [d,e] r ∧
        Final z r := by
  let e := event cur p b x.pool a q
  let op := command cur p q
  let charged := {x.pool with spent := e.state.ticks}
  have eq : tick cur p b c x a = commit cur p c x a op e := by
    simp only [tick,hit,live,op,e,event]
  rw [eq] at halt ⊢
  have offer := adviceStep (cur := cur) (p := p) (b := b) same hit a
  rcases classified (s := charged) (.inl live) c a op e.status e.mark with other|exit|fault
  · rcases other with alive|blocked|invalid
    · exact (halt alive).elim
    · exact .inr (.inl blocked)
    · exact .inl invalid
  · obtain ⟨ret,main,done⟩ := exit
    have act : Tasks.Step (model cur p b)
        (.running (told t x.pool.current.id q (request x.pool a))) (.exit (.inr a.value)) := by
      refine .schedule (engaged _ _ _) ?_
      rw [Simulation.decoded]
      unfold e at ret
      simp only [enact,ret]
      exact .exit main
    obtain ⟨u,v,moves⟩ := two offer act
    exact .inr (.inr ⟨u,v,_,moves,a.value,done,rfl⟩)
  · obtain ⟨why,bad,done⟩ := fault
    have act : Tasks.Step (model cur p b)
        (.running (told t x.pool.current.id q (request x.pool a))) (.fault why) := by
      refine .schedule (engaged _ _ _) ?_
      rw [Simulation.decoded]
      unfold e at bad
      simp only [enact,bad]
      exact .fault
    obtain ⟨u,v,moves⟩ := two offer act
    exact .inr (.inr ⟨u,v,_,moves,done⟩)

def Complete (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget) (c : Codes V)
    (fid : Nat) (seed : Seed) (xs : List (Answer V)) : Prop :=
  let start : System C V := initial cur p fid seed
  let z := run cur p b c start xs
  z.pool.stop ≠ .live ∧
  ∃ before a after entry ds t q,
    xs = before ++ a::after ∧ before.length + 1 ≤ 8*b.steps+3 ∧
    (∀ tail, run cur p b c start (before ++ a::tail) = z) ∧
    Raw.beginAt cur p fid = some entry ∧
    Tasks.Selection.Terminal.Replay (model cur p b)
      (Tasks.initial 0 ⟨entry,none⟩) ds (.running t) ∧ ds.length = 2*before.length ∧
    let y := run cur p b c start before
    y.pool.stop = .live ∧ Matches y t ∧ y.stack y.pool.current.id = some q ∧
    z = tick cur p b c y a ∧
    let op := command cur p q
    let e := event cur p b y.pool a q
    (LockStack.reject {y.pool with spent := e.state.ticks} a.arg op e.status e.mark = true ↔
      z.pool.stop = .invalid) ∧
    (z.pool.stop = .invalid ∨ (z.pool.stop = .deadlock ∧ LockStack.Cause a.arg op z.pool) ∨
      ∃ d f result, Tasks.Selection.Terminal.Replay (model cur p b)
        (Tasks.initial 0 ⟨entry,none⟩) (ds ++ [d,f]) result ∧ Final z result)

theorem complete (verified : check bs depth fid = some p)
    (long : 8*b.steps+3 ≤ xs.length) : Complete cur p b c fid seed xs := by
  let start : System C V := initial cur p fid seed
  let z := run cur p b c start xs
  have halt : z.pool.stop ≠ .live := termination long
  obtain ⟨front,a,tail,entry,ds,t,q,split,beginAt,history,len,active,same,_,seen,last,checked⟩ :=
    LockStack.terminal verified seed xs halt
  obtain ⟨spent,_,account⟩ := fromStart active
  have short : front.length + 1 ≤ 8*b.steps+3 := by
    have := account 0
    omega
  have stoppedAt : (tick cur p b c (run cur p b c start front) a).pool.stop ≠ .live := by
    rw [← last]
    exact halt
  refine ⟨halt,front,a,tail,entry,ds,t,q,split,short,?_,beginAt,history,len,active,same,seen,last,?_,?_⟩
  · intro rest
    rw [last]
    simp only [run,List.foldl_append,List.foldl_cons]
    exact stopped _ _ _ _ _ rest stoppedAt
  · have detector := LockStack.detect (cur := cur) (p := p) (b := b) (c := c)
      (LockStack.invariant seed fid front) active a seen
    rw [last]
    exact (LockStack.rejectIff _ _ _ _ _).trans detector.symm
  · rcases closing same seen active stoppedAt with invalid|dead|⟨u,v,result,play,done⟩
    · exact .inl (last ▸ invalid)
    · have blocked : z.pool.stop = .deadlock := by unfold z start; rw [last]; exact dead
      exact .inr (.inl ⟨blocked,checked.2 blocked⟩)
    · refine .inr (.inr ⟨u,v,result,Tasks.Selection.Terminal.joins history play,?_⟩)
      rw [last]
      exact done

#print axioms complete
end Makoto.S1.Cooperative.Network.Registry.Fuel

namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
namespace Passage.Frontier.ListenerSteps.Balance
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {left right : Ofuda.Header}

theorem finiteOutcomes {C V : Type} [DecidableEq V]
    (ok : scheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,left,right,fid))
    (cur : Raw.Cursor C) (b : Raw.Budget) (codes : Codes V) (seed : Seed)
    (answers : List (Network.Answer V)) (long : 8*b.steps+3 ≤ answers.length) :
    p.entry = some fid ∧ Generated.AllGoals p t ∧
    (∀ policy floor, Certified bs p
      (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker)))) ∧
    Registry.LockStack.Accounted cur p b codes fid seed answers ∧
    Registry.Fuel.Complete cur p b codes fid seed answers := by
  obtain ⟨entry,goals,program,account⟩ := allOutcomes ok cur b codes seed answers
  exact ⟨entry,goals,program,account,Registry.Fuel.complete (readScheduled ok).2.2.2 long⟩

#print axioms finiteOutcomes
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
