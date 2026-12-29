import HostCellAfterCode

/-! The worker pays at each of sites 36 through 41. A short
    send also pays at sites 42 and 43. Popping the empty else arm
    costs no tick. Save the exact cursor at a refused instruction. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open EchoWriteback (countOps countPath failure addition short)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

structure Route where
  body : EchoStart.Body
  inner : EchoHandoff.Inner
  j : Span
  l : Span
  saved : EchoStart.Saved
  clock : Nat

def Route.focus (x : Route) (i : Nat) : Raw.Window :=
  if i < 6 then ⟨x.inner.body,9+i⟩ else ⟨failure x.j x.l,i-6⟩

def Route.tail (x : Route) (i : Nat) : Raw.Spine Raw.Window :=
  if i < 6 then (Complete.pending x.body x.inner 9).stack.tail
  else (Complete.pending x.body x.inner 15).stack

def Route.here (x : Route) (i : Nat) : Config :=
  EchoStart.cursor x.saved (x.clock+i) (.block (x.focus i) :: x.tail i)

def Route.afterFetch (x : Route) (i : Nat) : Config :=
  EchoStart.cursor x.saved (x.clock+i+1)
    (.block ⟨(x.focus i).body,(x.focus i).pc+1⟩ :: x.tail i)

def cost (stops : Bool) : Nat := if stops then 8 else 6

def turns (stops : Bool) : Nat := (if stops then 2 else 1) + 6

def Route.finish (x : Route) (stops : Bool) : Config :=
  EchoStart.cursor x.saved (x.clock+cost stops)
    (if stops then x.body.inside 16 else (Complete.pending x.body x.inner 15).stack)

structure Halt (x : Route) (stops : Bool) (input : Mem) (c : Config) (m : Mem) : Prop where
  short : 64 < x.clock + cost stops
  exactSite : place Raw.machine c.live.stack = 36 + (64 - x.clock)
  cursor : c = x.here (64 - x.clock)
  endTick : c.ticks = 64
  spentNow : spent Raw.machine root.budget c = true
  saved : c.saved = x.saved
  stable : Stable input m

def Path (p : Schema.Program) (f : Func) (x : Route) (stops : Bool) (input out : Mem)
    (n : Nat) (c : Config) (m : Mem) : Prop :=
  (∃ t u, Complete.run p f n c m = some (.cutoff t u) ∧ Halt x stops input t u) ∨
  (x.clock + cost stops ≤ 64 ∧ Complete.run p f n c m = some (.done (x.finish stops) out))

variable {p : Schema.Program} {f : Func} {x : Route} {n i : Nat} {input m u out : Mem}
    {k : StmtKind} {adv : Raw.Advice} {stops : Bool} {loc : Span} {t : Config}

theorem pop (room : x.clock + 6 ≤ 64) (p : Schema.Program) (f : Func) (out input : Mem) :
    Path p f x false input out 1 (Complete.arm (x.finish false)) out := by
  exact .inr ⟨room,rfl⟩

theorem advance
    (site : (x.focus i).body[(x.focus i).pc]? = some ⟨k,36+i,loc⟩)
    (few : i < cost stops) (now : x.clock + i ≤ 64)
    (same : Stable input m)
    (ran : HostLive.Machine.perform p m k = .ok ⟨u,adv,none⟩)
    (noWait : adv.moreTasks = false)
    (route :
      let e := Raw.act Raw.machine root.budget (x.afterFetch i) (Raw.plan p adv ⟨k,36+i,loc⟩)
      e.status = .running ∧ e.state = t)
    (later : x.clock + (i+1) ≤ 64 → Path p f x stops input out n t u) :
    Path p f x stops input out (n+1) (x.here i) m := by
  have read : Raw.machine.fetch (x.focus i) =
      some (⟨k,36+i,loc⟩,⟨(x.focus i).body,(x.focus i).pc+1⟩) := by
    simp [Raw.machine,Raw.advance,site]
  by_cases room : x.clock + (i+1) ≤ 64
  · have act : let e := Raw.step Raw.machine p root.budget adv (x.here i)
               e.status = .running ∧ e.state = t := by
      have enough : ¬ x.clock + i + 1 > 64 := by omega
      simp only [Route.here,EchoStart.cursor,Raw.step,Raw.dispatch,read,Raw.fetch,noWait,
        Bool.and_false,Bool.false_eq_true,if_false,root,enough]
      exact route
    obtain ⟨running,state⟩ := act
    have free : spent Raw.machine root.budget (x.here i) = false := by
      simp [spent,Route.here,EchoStart.cursor,read,root]; omega
    have data : effectAt Raw.machine (HostLive.Machine.engine emptyObs) p f m (x.here i).live.stack =
        .ok ⟨u,adv,none⟩ := by
      simp only [Route.here,EchoStart.cursor,effectAt,read]
      exact ran
    have move : Complete.run p f (n+1) (x.here i) m = Complete.run p f n t u := by
      rw [Complete.run]
      simp only [free,Bool.false_eq_true,if_false,data,running,state]
      rfl
    unfold Path
    rw [move]
    exact later room
  · have full : spent Raw.machine root.budget (x.here i) = true := by
      simp [spent,Route.here,EchoStart.cursor,read,root]; omega
    have atEnd : 64 - x.clock = i := by omega
    refine .inl ⟨x.here i,m,by rw [Complete.run]; simp [full],by omega,?_,by rw [atEnd],
      by change x.clock+i = 64; omega,full,rfl,same⟩
    simp only [Route.here,EchoStart.cursor,Raw.Full.place,read,Option.map_some,Option.getD_some,atEnd]

#print axioms pop
#print axioms advance
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After
