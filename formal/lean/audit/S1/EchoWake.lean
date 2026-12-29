import EchoPendingExit
import Cooperative

/-! Retain the parent permit while selecting projected service steps.
    A worker may signal before a park, during the wait, or after
    another worker has already awakened the parent. -/

namespace Makoto.S1.EchoWake
open Schema Tasks Raw.Full EchoCounter
set_option autoImplicit false
set_option maxHeartbeats 4000000

inductive Stage where
  | load (credit : Bool)
  | test (value : V) (credit : Bool)
  | park (credit : Bool)
  | waiting
  | woken (credit : Bool)
  | stop (credit : Bool)

def localFrame (limit : Nat) : Stage → Frame
  | .load _ => .poll limit
  | .test v _ => .test limit v
  | .park _ | .waiting | .woken _ => .park limit
  | .stop _ => .stop

def post : Stage → Stage
  | .load _ => .load true
  | .test v _ => .test v true
  | .park _ => .park true
  | .waiting => .woken false
  | .woken _ => .woken true
  | .stop _ => .stop true

def decideAt (g : Func) (n : Nat) (x : V) (b : Bool) : Stage :=
  if checkLoad g n x then .stop b else .park b

def statusOf (c : Cooperative.Codes V) : Stage → Cooperative.Meta V
  | .waiting => {id := mainId,wait := .park none}
  | .woken b => {id := mainId,permit := b,wake := some c.ok}
  | .load b | .test _ b | .park b | .stop b => {id := mainId,permit := b}

theorem advertised (c : Cooperative.Codes V) (z : Stage) (n : Nat) :
    Cooperative.unpark c (statusOf c z) = statusOf c (post z) ∧ localFrame n (post z) = localFrame n z := by
  cases z <;> exact ⟨rfl,rfl⟩

theorem sleeping (c : Cooperative.Codes V) (now : Nat) :
    Cooperative.park c now Cooperative.never (statusOf c (.park false)) =
      (statusOf c .waiting,none) ∧
    Cooperative.park c now Cooperative.never (statusOf c (.park true)) =
      (statusOf c (.load false),some c.ok) := by
  simp [Cooperative.park,statusOf]

theorem deliveredWake (c : Cooperative.Codes V) (b : Bool) (k : V → Frame) (n : Nat) :
    Cooperative.resume (fun _ v => k v) ⟨statusOf c (.woken b),localFrame n (.woken b)⟩ =
      ⟨statusOf c (.load b),k c.ok⟩ := rfl

structure Context where
  entry : Func
  limit : Nat
  id : Nat
  cell : Nat
  tag : Nat

structure Scene where
  pool : ServicePool
  stage : Stage

def Context.machine (d : Context) := service d.entry d.limit d.id d.cell

def parent (d : Context) (u : ServicePool) (z : Stage) :=
  u.resume mainId d.tag (localFrame d.limit z)

def loaded (d : Context) (u : ServicePool) (x : Int) :=
  after u mainId d.tag d.id d.cell .poll (fun _ v => .test d.limit v) x

def served (d : Context) (u : ServicePool) (i tag : Nat) (x : Int) :=
  after u i tag d.id d.cell .service (fun _ _ => .notify) x

def retire (u : ServicePool) (i tag : Nat) :=
  {u with tasks := u.tasks.put i (some (.done tag unit))}

inductive Move (d : Context) : Scene → Scene → Prop where
  | load {u : ServicePool} {b x} (found : u.cells.read d.id = some ⟨.atomic,d.cell,word x⟩) :
      Move d ⟨u,.load b⟩ ⟨loaded d u x,.test (word x) b⟩
  | test {u v b} :
      Move d ⟨u,.test v b⟩
        ⟨parent d u (decideAt d.entry d.limit v b),decideAt d.entry d.limit v b⟩
  | consume {u} : Move d ⟨u,.park true⟩ ⟨parent d u (.load false),.load false⟩
  | block {u} : Move d ⟨u,.park false⟩ ⟨u,.waiting⟩
  | wake {u b} : Move d ⟨u,.woken b⟩ ⟨parent d u (.load b),.load b⟩
  | serve {u : ServicePool} {z i t x} (ne : i ≠ mainId)
      (live : u.tasks.read i = some (.live t .serve))
      (found : u.cells.read d.id = some ⟨.atomic,d.cell,word x⟩) :
      Move d ⟨u,z⟩ ⟨served d u i t x,z⟩
  | signal {u : ServicePool} {z i t} (ne : i ≠ mainId)
      (live : u.tasks.read i = some (.live t .notify)) :
      Move d ⟨u,z⟩ ⟨u.resume i t .done,post z⟩
  | finish {u : ServicePool} {z i t} (ne : i ≠ mainId)
      (live : u.tasks.read i = some (.live t .done)) :
      Move d ⟨u,z⟩ ⟨retire u i t,z⟩

def Active (d : Context) (s : Scene) :=
  Running d.entry d.limit d.id d.cell s.pool ∧
    s.pool.tasks.read mainId = some (.live d.tag (localFrame d.limit s.stage))

def Valid (d : Context) (f : Site → Stmt) :=
  d.limit ≤ ceiling ∧ 0 < d.id ∧ ∀ a, recognize (f a) = some a

#print axioms advertised
#print axioms sleeping
#print axioms deliveredWake
end Makoto.S1.EchoWake
