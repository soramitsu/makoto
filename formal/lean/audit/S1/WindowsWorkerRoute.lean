import HostTypedForkPost
import HostScheduleResultJoiner

/-! Expose the program counters and handle on one replay. The parent's
    local steps include the successful arm of the spawn result. The
    worker must begin at the decoded target of that exact spawn. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {code : Codes Raw.Full.Value}
    {x : System Raw.Window Raw.Full.Value} {cfg last : Raw.Config Raw.Window}
    {xs : List (Network.Answer Raw.Full.Value)}

def childAt (p : Schema.Program) (b : Raw.Budget) (code : Codes Raw.Full.Value)
    (x : System Raw.Window Raw.Full.Value) (xs : List (Network.Answer Raw.Full.Value)) :=
  tick Raw.machine p b code (beforeJoin p b code x (request true) xs) (consume x.pool.next)

def Route (p : Schema.Program) (b : Raw.Budget) (code : Codes Raw.Full.Value)
    (x : System Raw.Window Raw.Full.Value) (cfg last : Raw.Config Raw.Window)
    (xs : List (Network.Answer Raw.Full.Value)) (fid : Nat) :=
  let y := beforeJoin p b code x (request true) xs
  let w := childAt p b code x xs
  Path p b code x cfg last (request true) (consume x.pool.next) xs ∧
    command Raw.machine p cfg = .spawn fid ∧
    y.pool.spent = last.ticks ∧ y.pool.current = x.pool.current ∧
    y.pool.log = (x.pool.current.id,.handle (some x.pool.next)) :: x.pool.log ∧
    w.pool = picked y.pool x.pool.next ∧ w.pool.stop = .live ∧ w.pool.locks = [] ∧
    w.stack w.pool.current.id = Raw.beginAt Raw.machine p fid ∧
    {(leftOver b last) with steps := (leftOver b last).steps + w.pool.spent} = b

theorem route {fid : Nat}
    (path : Path p b code x cfg last (request true) (consume x.pool.next) xs)
    (op : command Raw.machine p cfg = .spawn fid)
    (time : (beforeJoin p b code x (request true) xs).pool.spent = last.ticks) :
    Route p b code x cfg last xs fid := by
  obtain ⟨pending,who,log⟩ := reached path op
  have hit := path.atJoin
  rw [← who] at hit
  obtain ⟨pool,child,_⟩ := waitingOn (codes := code) pending hit path.what path.valid path.fits
    path.handle
  refine ⟨path,op,time,who,log,pool,?_,?_,?_,?_⟩
  · unfold childAt; rw [pool]; exact pending.1
  · unfold childAt; rw [pool]; exact pending.2.1
  · unfold childAt; rw [pool]; exact child
  · have fits := path.fits
    rw [time] at fits
    unfold childAt
    rw [pool]
    simp [picked,leftOver,time,Nat.sub_add_cancel fits]

#print axioms route
end Makoto.S1.Cooperative.Network.Typed.Fork
