import HostLocalReplayEntry
import EchoStatsRun

/-! The four record updates are ordinary nested calls. Replay their
    precise trace and check the eight generated claims at the resumed
    caller frames, including the two saturated updates. -/
namespace Makoto.S1.HostLive.StaticFlow.StatsTest
open Schema Raw Full Goal LocalReplay
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def resumed (frames : List Calls.Act) : List Full.Value :=
  (frames.filter (·.fid == 18)).map fun a => Goal.slot a.store 1

def expected : List Full.Value :=
  let maxPair := EchoLock.stats EchoStats.top EchoStats.top
  [Full.empty,EchoLock.stats 0 0,EchoLock.stats 5 5,EchoLock.stats 5 5,
   EchoLock.stats 12 7,EchoLock.stats 12 7,maxPair,maxPair,maxPair,maxPair,maxPair]

/-- Slot 1 is first bound after the constructor by the move into that slot.
    Binders 2,4,6,8,10 see this state and the four subsequent updates.
    Each resumed call and its assertion give consecutive samples. -/
def valuation (values : List Full.Value) : Valuation
  | .free i _ => image (values[i-1]?.getD Full.empty)
  | .bound _ => .unit

def claims : List Term :=
  let n := EchoStats.top
  [EchoStats.invariant (EchoStats.pair 2),EchoStats.equal (EchoStats.pair 4) 5 5,
   EchoStats.invariant (EchoStats.pair 4),EchoStats.equal (EchoStats.pair 6) 12 7,
   EchoStats.invariant (EchoStats.pair 6),EchoStats.equal (EchoStats.pair 8) n n,
   EchoStats.invariant (EchoStats.pair 8),EchoStats.equal (EchoStats.pair 10) n n]

def catches (log : Trace) : Bool :=
  decide (log.ticks = 94 ∧ log.frames.length = 106 ∧ log.value = Full.unit ∧
    resumed log.frames = expected ∧
    (log.frames.getLast?.bind fun frame => frame.store.locals[1]?) =
      some (EchoLock.stats EchoStats.top EchoStats.top))

def declaration (f : Func) : Bool :=
  f.test && f.name.modName == "echo" && f.name.name == "records_keep_sent_below_received" &&
  f.params.isEmpty && f.requires.isEmpty && f.ensures.isEmpty && !f.mayDiverge &&
  decide (f.ret = .Unit) && (f.body.any fun body =>
    decide (body.map (·.site) = List.range 11 ∧ calleesIn body = [15,16,16,16,16]))

def verify (p : Schema.Program) : Bool :=
  StatsRun.verify p && (p.fns[18]?.any fun f => declaration f &&
    ((PairQuestions.goals p f).any fun rows => decide (rows.map (·.goal.claim) = claims))) &&
    (LocalReplay.entry p 18 [] 94 106).any catches

def verifyBytes (bs : List UInt8) := (WindowRows.decode bs).any verify

variable {p : Schema.Program} {f : Func} {rows : EchoStats.Rows} {log : Trace}
  {c : Config Window} {t : Store} {obs : Machine.Obs}

theorem atFrames [Meaning] (same : rows.map (·.goal.claim) = claims)
    {frames : List Calls.Act} (seen : resumed frames = expected) :
    ∀ q ∈ rows, q.goal.claim.holds p (valuation (resumed frames)) := by
  intro q member
  have mem : q.goal.claim ∈ claims := by
    rw [← same]
    exact List.mem_map.mpr ⟨q,member,rfl⟩
  rw [seen]
  generalize q.goal.claim = claim at mem ⊢
  simp only [claims,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [EchoStats.invariant,EchoStats.equal,EchoStats.layout,EchoStats.pair,
      StatsRefinement.invariant,PairQuestions.equal,valuation,expected,EchoLock.stats,
      image,label,number,EchoStats.top]

structure Evidence (p : Schema.Program) (f : Func) (rows : EchoStats.Rows) (log : Trace)
    (c : Config Window) (t : Store) : Prop where
  other : StatsRun.Bundle p
  table : declaration f = true
  graph : HostQuestions.goals p f = none
  generated : PairQuestions.goals p f = some rows
  labels : EchoStats.labels rows = EchoStats.testLabels
  valid : ∀ [m : Meaning], ∀ q ∈ rows, @Obligation.Valid m p q.goal
  matched : rows.map (·.goal.claim) = claims
  checked : LocalReplay.Checked p 18 f [] 94 106 log c t
  pinned : catches log = true

theorem verified (ok : verify p = true) :
    ∃ f rows log c t, Evidence p f rows log c t := by
  simp only [verify,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨stats,g,idx,decl,rs,rows,claimsOK⟩,trace,ran,exactLog⟩ := ok
  have proof := StatsRun.verified stats
  obtain ⟨f,gs,fn,none,generated,labels,valid⟩ := proof.questions.test
  rw [idx] at fn
  cases fn
  rw [rows] at generated
  cases generated
  obtain ⟨h,ctrl,store,evidence⟩ := LocalReplay.checked ran
  cases Option.some.inj (evidence.fn.symm.trans idx)
  exact ⟨g,rs,trace,ctrl,store,proof,decl,none,rows,labels,valid,claimsOK,evidence,exactLog⟩

theorem post [Meaning] (test : Evidence p f rows log c t) (u : Store) (v : Full.Value) :
    Promises p f [] u v := by
  have decl := test.table
  simp only [declaration,Bool.and_eq_true,List.isEmpty_iff] at decl
  simp [Promises,Goal.Post,decl.1.1.1.2]

theorem satisfies [Meaning] (test : Evidence p f rows log c t) (input : Calls.Oracle)
    (obs : Machine.Obs) (w : Effects.World) (b : Budget) (depth : 0 < b.depth)
    (limit : Bool) (fuel : Nat)
    (time : limit = false → 2 ≤ b.depth ∧ 94 ≤ b.steps ∧ 106 ≤ fuel) :
    Machine.VC.satisfies p 18 [] input obs w b fuel limit
      (fun p g ctrl m world v => ctrl.ticks = 94 ∧ v = Full.unit ∧
        m.input = input ∧ world = w ∧ Promises p g [] m.live.store v) := by
  obtain ⟨pos,g,x,a,idx,start,prep,all⟩ :=
    LocalReplay.satisfies test.checked depth time input obs w
  cases Option.some.inj (idx.symm.trans test.checked.fn)
  refine ⟨pos,f,x,a,test.checked.fn,start,prep,fun tape => ?_⟩
  specialize all tape
  dsimp only at all ⊢
  split at all
  · exact all
  · obtain ⟨correct,ticks,value,oracle,same⟩ := all
    have eq := of_decide_eq_true test.pinned
    exact ⟨correct,ticks.trans eq.1,value.trans eq.2.2.1,oracle,same,post test _ _⟩

theorem total [Meaning] (test : Evidence p f rows log c t)
    (input : Calls.Oracle) (obs : Machine.Obs) (w : Effects.World) (b : Budget)
    (fuel : Nat) (time : 2 ≤ b.depth ∧ 94 ≤ b.steps ∧ 106 ≤ fuel) (tape : Machine.Tape obs) :
    ∃ out, drive machine (Machine.engine obs) p f b fuel c (startMemory f 18 t b input w tape) =
        .success out ∧
      Full.Correct machine (Machine.engine obs) p f b c (startMemory f 18 t b input w tape) out ∧
      out.state.ticks = 94 ∧ out.history.length = 106 ∧ out.value = Full.unit ∧
      out.memory.calls.input = input ∧ out.memory.world = w ∧ out.memory.tape = tape ∧
      out.memory.calls.live.store.locals[1]? = some (EchoLock.stats EchoStats.top EchoStats.top) ∧
      Promises p f [] out.memory.calls.live.store out.value ∧
      resumed (out.history.map (·.calls.live)) = expected ∧
      ∀ q ∈ rows, q.goal.claim.holds p (valuation (resumed (out.history.map (·.calls.live)))) := by
  obtain ⟨out,run,correct,frames,value,ticks,oracle,same,tapeOK⟩ :=
    LocalReplay.actual test.checked time input w tape
  obtain ⟨charged,size,last,seen,finalStore⟩ := of_decide_eq_true test.pinned
  rw [← frames] at size seen finalStore
  rw [List.length_map] at size
  refine ⟨out,run,correct,ticks.trans charged,size,value.trans last,oracle,same,tapeOK,?_,
    post test _ _,seen,atFrames test.matched seen⟩
  obtain ⟨cuts,done,_⟩ := correct.2.2.2.2
  simpa [done] using finalStore

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p f rows log c t, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧
      Evidence p f rows log c t := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  obtain ⟨f,rows,log,c,t,test⟩ := verified yes
  exact ⟨p,f,rows,log,c,t,decoded,uniqueAt decoded,test⟩

#print axioms total
#print axioms satisfies
#print axioms checked
#print axioms atFrames
#print axioms verified
end Makoto.S1.HostLive.StaticFlow.StatsTest
