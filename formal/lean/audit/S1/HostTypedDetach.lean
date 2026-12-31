import HostCellReturnLink
import HostTypedSolo

/-! Single-parent scheduler boundary at the first Echo launch. The
    clock, history and both registered payloads are arbitrary. The
    child is in the queue only for an admitted spawn. -/
namespace Makoto.S1.Cooperative.Network.Typed.Detach
open Schema HostLive.StaticFlow.CellStep
open Mutex (Start)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (root)
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {V : Type} {p : Schema.Program} {b : Raw.Budget} {codes : Codes V}
    {q u c : Post.Config} {ad : Raw.Advice} {i : Nat}

inductive Mode where
  | start | denied | pending | detached
  deriving DecidableEq

def result (yes : Bool) : Mode := if yes then .pending else .denied

structure Context (V : Type) where
  seed : Seed
  now : Nat
  cells : Cells.Store V
  log : List (Nat × Network.Reply V)

def Mode.child : Mode → Bool
  | .pending | .detached => true
  | _ => false

def Mode.replies : Mode → List (Nat × Network.Reply V)
  | .start => []
  | .denied => [(1,.handle none)]
  | .pending => [(1,.handle (some 2))]
  | .detached => [(1,.unit),(1,.handle (some 2))]

def Context.pool (x : Context V) (m : Mode) (n : Nat) : Pool V :=
  {seed := x.seed,now := x.now,cells := x.cells,log := m.replies ++ x.log,
   spent := n,newCell := 3,next := if m.child then 3 else 2,
   rest := if m.child then [⟨{id := 2,detached := decide (m = .detached)},()⟩] else []}

def Context.state (x : Context V) (c : Post.Config) (m : Mode) (q : Post.Config) :
    System Raw.Window V :=
  ⟨x.pool m q.ticks,fun id => if id = 1 then some q else if id = 2 && m.child then some c else none⟩

def response (v : V) (ad : Raw.Advice) (yes : Bool := false) (target : Nat := 0) :
    Network.Answer V :=
  {encode v ad with arg := target,allocation := yes}

private theorem stable (x : Pool V) (a : Network.Answer V)
    (quiet : switches (command Raw.machine p q) = false)
    (safe : a.localStep.switches = false)
    (away : command Raw.machine p q ≠ .enterLock) :
    Raw.step Raw.machine p b (advise x a (command Raw.machine p q)) q =
      Raw.step Raw.machine p b a.localStep q := by
  simp only [advise,quiet,← safe]
  cases stack : q.live.stack with
  | nil => simp [Raw.step,stack,Raw.dispatch]
  | cons hd tl =>
    cases hd with
    | loop l phase => cases phase <;> simp [Raw.step,stack,Raw.dispatch,Raw.phaseStep]
    | block w =>
      cases hit : Raw.machine.fetch w with
      | none => simp [Raw.step,stack,Raw.dispatch,hit,Raw.fetch]
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        have free : Raw.locking stmt = false := by
          cases h : stmt.kind <;> first | rfl | simp [Raw.locking,h]
          simp [command,stack,hit,decode,h] at away
        simp only [Raw.step,stack,Raw.dispatch,hit,Raw.fetch,free,Bool.false_and,
          Bool.false_eq_true,↓reduceIte]
        have plan :
            Raw.plan p {a.localStep with moreTasks := !(liveOthers x).isEmpty} stmt =
              Raw.plan p a.localStep stmt := by
          cases h : stmt.kind <;> simp [Raw.plan,h,Raw.atom,Raw.invoke]
          all_goals rename_i callee _ _; cases callee; rfl
        rw [plan]

variable [DecidableEq V]

theorem active (x : Context V) (m : Mode) (a : Network.Answer V)
    (quiet : switches (command Raw.machine p q) = false)
    (safe : a.localStep.switches = false)
    (away : command Raw.machine p q ≠ .enterLock) :
    tick Raw.machine p b codes (x.state c m q) a =
      commit Raw.machine p codes (x.state c m q) a (command Raw.machine p q)
        (Raw.step Raw.machine p b a.localStep q) := by
  rw [← stable (x.pool m q.ticks) a quiet safe away]
  rfl

theorem ordinary (x : Context V) (m : Mode) (v : V)
    (what : command Raw.machine p q = .ordinary)
    (safe : ad.switches = false) (ran : (Raw.step Raw.machine p b ad q).status = .running) :
    tick Raw.machine p b codes (x.state c m q) (response v ad) =
      x.state c m (Raw.step Raw.machine p b ad q).state := by
  rw [active _ _ _ (by rw [what];rfl) safe (by simp [what]),what]
  simp only [commit,response,encode,ran,transit,effect]
  refine congrArg (System.mk _) ?_
  funext id
  by_cases first : id = 1 <;> simp [stacks,Context.state,Context.pool,first,ran]

theorem spawn (x : Context V) (yes : Bool) (v : V)
    (what : command Raw.machine p q = .spawn 14)
    (starts : Raw.beginAt Raw.machine p 14 = some c)
    (ran : (Raw.step Raw.machine p b {} q).status = .running) :
    tick Raw.machine p b codes (x.state c .start q) (response v {} yes) =
      x.state c (result yes) (Raw.step Raw.machine p b {} q).state := by
  rw [active _ _ _ (by rw [what];rfl) rfl (by simp [what]),what]
  simp only [commit,response,encode,ran,transit,effect]
  cases yes <;> simp [Context.state,Context.pool,Network.spawn,Mode.child,result,liveOthers,
    answer,save,Mode.replies] <;> funext id
  all_goals
    by_cases first : id = 1 <;> by_cases second : id = 2 <;>
      simp [stacks,first,second,ran,starts]

theorem detach (x : Context V) (v : V)
    (what : command Raw.machine p q = .sync .TaskDetach)
    (safe : ad.switches = false) (ran : (Raw.step Raw.machine p b ad q).status = .running) :
    tick Raw.machine p b codes (x.state c .pending q) (response v ad false 2) =
      x.state c .detached (Raw.step Raw.machine p b ad q).state := by
  rw [active _ _ _ (by rw [what];rfl) safe (by simp [what]),what]
  simp only [commit,response,encode,ran,transit,effect]
  refine congrArg (System.mk _) ?_
  funext id
  by_cases first : id = 1 <;> simp [stacks,Context.state,Context.pool,first,ran,Mode.child]

#print axioms spawn
#print axioms detach
#print axioms active
#print axioms ordinary
end Makoto.S1.Cooperative.Network.Typed.Detach
