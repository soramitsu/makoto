import HostTaskRoundLockOrigin

/-! Track the payload stored at the first mutex. The callback
    can only increase either field, saturating the received field and
    bounding bytes sent by the new received count. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Tasks.Selection (fork readCell readCell_iff)
open Cycle (Stamp)
variable {m : Mutex.Machine} {r t u : Mutex.Table} {yes charge : Bool}
    {q w : Mutex.Start} {s : Stamp} {misses : Nat}

open EchoLock (stats statsValue)
open EchoLock.Record (Word word recValue top)
open Mutex.Accept
variable {a : HostBox.Request emptyObs} {o : Heap.Oracle} {act : Mutex.Act}
    {worker : Raw.Budget} {id tag : Nat} {rx tx x y : Int} {d : Continuous.Lock}
    {call : Tasks.Lock Mutex.Start Raw.Full.Value Raw.Full.Fault}

structure Statistics (r : Mutex.Table) (rx tx : Int) : Prop where
  fresh : 1 < r.cells.next
  cell : r.cells.read 1 = some ⟨.mutex,2,stats rx tx⟩
  valid : statsValue (stats rx tx) = true

def received (rx x : Int) := min (rx+x) top
def sent (rx tx x y : Int) := min (tx+y) (received rx x)

theorem Statistics.limits (inv : Statistics r rx tx) :
    Word rx ∧ Word tx ∧ tx ≤ rx := by
  simpa only [statsValue,stats,number,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using inv.valid

theorem recordStep (origin : Origin p worker q (.withLock 1 tag call))
    (inv : Statistics r rx tx) :
    tag = 2 ∧ ∃ n d x y ticks,
      Continuous.inspect p worker n q = some d ∧
      d.request.id = 1 ∧ d.request.got = EchoLock.Record.word x ∧ d.request.put = EchoLock.Record.word y ∧
      Word x ∧ Word y ∧ call = Continuous.call p worker d ∧
      Continuous.Update p worker d (stats rx tx) (recValue rx tx x y) ticks ∧
      statsValue (recValue rx tx x y) = true ∧
      rx ≤ received rx x ∧ tx ≤ sent rx tx x y := by
  obtain ⟨n,d,checked,index,rfl,rfl,_⟩ := origin
  have reached := Continuous.reached checked
  obtain ⟨x,y,ticks,got,put,hx,hy,paid⟩ := Continuous.charged reached inv.valid
  refine ⟨rfl,n,d,x,y,ticks,checked,index.symm,got,put,hx,hy,rfl,paid,?_⟩
  obtain ⟨_,_,_,_,shape⟩ := EchoLock.Record.structural reached.recognized
  have known := shape.stats
  obtain ⟨hr,hs,le⟩ := inv.limits
  have hr' := (StatsRefinement.range known).mp hr
  have hs' := (StatsRefinement.range known).mp hs
  have hx' := (StatsRefinement.range known).mp hx
  have hy' := (StatsRefinement.range known).mp hy
  have valid := (StatsRefinement.pair_iff (r := received rx x)
    (s := sent rx tx x y) known).mp paid.valid
  refine ⟨?_,?_⟩
  · simp only [recValue,statsValue,stats,number,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨valid.1,valid.2.1⟩,valid.2.2⟩
  unfold sent received top
  omega

theorem noLockFault (origin : Origin p worker q (.withLock 1 tag call))
    (inv : Statistics r rx tx) {why : Raw.Full.Fault} :
    ¬ Tasks.Fire m r i j (.withLock 1 tag call) (.fault why) := by
  obtain ⟨rfl,_,d,_,_,_,_,_,_,_,_,_,rfl,update,_⟩ := recordStep origin inv
  intro hit
  cases hit with
  | lockFault found ran =>
    rw [inv.cell] at found
    cases found
    change Continuous.pay p (Mutex.Accept.Nested.After.PostCount.allowance worker d.node) d.request (stats rx tx) = _ at ran
    rw [update.paid] at ran
    contradiction


#print axioms Statistics.limits
#print axioms recordStep
#print axioms noLockFault
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
