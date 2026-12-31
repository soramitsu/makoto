import HostTypedHost

/-! A single live task can call the monotonic clock, sleep or sleep
    until an absolute deadline. Use the actual checked host invocation
    and the admitted reply at the tape head. All scheduler decisions
    continue to run through Network.tick, including suspension and wake. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock
open Schema HostLive
open Raw.Full (number)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C : Type} {obs : Machine.Obs}

inductive Reading where
  | other
  | steady (status : Int)
  | sleep (relative : Bool) (delay : Nat) (status : Int)

/-- The scalar's width is part of the checked host signature. -/
def sample (a : HostLive.Site) (status : Int) : Reading :=
  match a.op with
  | .SteadyMs => .steady status
  | .Sleep => .sleep true (scalarAt a.actuals .U32 0).toNat status
  | .SleepUntil => .sleep false (scalarAt a.actuals .U64 0).toNat status
  | _ => .other

def read (p : Schema.Program) (m : Machine.Memory obs) (k : StmtKind) : Reading :=
  match Machine.check p m.calls k with
  | some (_,a) => sample a (m.tape 0 a).val.status
  | none => .other

def inspect (cur : Raw.Cursor C) (p : Schema.Program) (q : Raw.Config C)
    (m : Machine.Memory obs) : Reading :=
  match q.live.stack with
  | .block code :: _ =>
    match cur.fetch code with
    | some (stmt,_) => read p m stmt.kind
    | none => .other
  | _ => .other

def Reading.issue (r : Reading) (a : Answer Raw.Full.Value) : Answer Raw.Full.Value :=
  match r with
  | .other => a
  | .steady z => {a with arg := z.toNat,value := number z .I64}
  | .sleep _ d z => {a with arg := d,value := number z .I64}

def wakeAt (now : Nat) (relative : Bool) (d : Nat) :=
  if relative then min never (now + d) else d

/-- A singleton task cannot receive cancellation from a second task.
    A future deadline at the scheduler's sentinel has no wakeup. -/
def Reading.accept (r : Reading) (codes : Codes Raw.Full.Value) (now : Nat) : Bool :=
  match r with
  | .sleep rel d z =>
    let endTime := wakeAt now rel d
    decide (number z .I64 = codes.ok ∧ (endTime ≤ now ∨ endTime ≠ never))
  | _ => true

variable {S : Type}
abbrev Engine (S : Type) := Raw.Full.Engine S Raw.Full.Value Raw.Full.Fault

def playWith (eng : Engine S) (view : S → Machine.Memory obs)
    (cur : Raw.Cursor C) (p : Schema.Program) (f : Func) (b : Raw.Budget)
    (codes : Codes Raw.Full.Value) (idle : Raw.Full.Value) :
    Nat → System C Raw.Full.Value → S → Option (Playback C S Raw.Full.Value)
  | 0,_,_ => none
  | n+1,x,m => do
    let q ← x.stack x.pool.current.id
    let .ok r := Raw.Full.effectAt cur eng p f m q.live.stack | none
    if Raw.Full.spent cur b q then none else
    if eng.shape p f r.data then
      let t := inspect cur p q (view m)
      if t.accept codes x.pool.now then
        let a := t.issue (encode (r.result.getD idle) r.advice)
        let y := tick cur p b codes x a
        match (Raw.step cur p b r.advice q).status,r.result,y.pool.stop with
        | .running,none,.live =>
          let next ← playWith eng view cur p f b codes idle n y r.data
          some {next with answers := a :: next.answers, history := r.data :: next.history}
        | .returned,some v,.returned _ =>
          if eng.finish p f r.data v then some ⟨y,r.data,[a],[r.data]⟩ else none
        | _,_,_ => none
      else none
    else none

abbrev play (cur : Raw.Cursor C) (p : Schema.Program) (f : Func) (b : Raw.Budget)
    (codes : Codes Raw.Full.Value) (idle : Raw.Full.Value) (n : Nat)
    (x : System C Raw.Full.Value) (m : Machine.Memory obs) :=
  playWith (Machine.engine obs) id cur p f b codes idle n x m

abbrev reservePlay (oracle : HostBox.Oracle)
    (cur : Raw.Cursor C) (p : Schema.Program) (f : Func) (b : Raw.Budget)
    (codes : Codes Raw.Full.Value) (idle : Raw.Full.Value) (n : Nat)
    (x : System C Raw.Full.Value) (m : HostBox.Memory obs) :=
  playWith (HostReserve.engine obs oracle) HostBox.Memory.host cur p f b codes idle n x m

end Makoto.S1.Cooperative.Network.Typed.Clock
