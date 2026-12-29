import HostCellStep
import Switch

/-! Echo's two optional wrappers use the same ownership transfer. The raw
    cursor enters the selected branch. The disjoint frame consumes the
    optional, binds and moves a granted reference twice, or cleans up a
    previously installed mutex on the second denial. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def optionSlot : Tasks.Kind → Nat | .mutex => 9 | .atomic => 14

def switchOp : Tasks.Kind → EchoShared.Op
  | .mutex => .unwrap 14 9 11 10 15 16 none "2"
  | .atomic => .unwrap 20 14 16 15 21 23 (some (22,12)) "2"

def finalOp : Tasks.Kind → EchoShared.Op
  | .mutex => .move 17 12 10
  | .atomic => .move 24 17 15

def pick (yes : Bool) : Raw.Advice := {arm := if yes then 0 else 1}

def localKind : Tasks.Kind → Makoto.S1.Value → Bool
  | .mutex,.shared (.mutex i) | .atomic,.shared (.atomic i) => decide (0 < i)
  | _,_ => false

variable {obs : Machine.Obs}

def unwrapPath (p : Schema.Program) (b : Raw.Budget) (q : Node obs)
    (k : Tasks.Kind) (grant : Bool) : Option (Raw.Config Raw.Window) := do
  let ctrl ← advance p b q (switchOp k) (pick grant)
  let first := Raw.step Raw.machine p b {} ctrl
  if grant then
    guard (first.status == .running)
    let pop := Raw.step Raw.machine p b {} first.state
    guard (pop.status == .running)
    advance p b {q with ctrl := pop.state} (finalOp k)
  else
    let done ← match k with
      | .mutex => some first
      | .atomic => do
        guard (first.status == .running)
        pure (Raw.step Raw.machine p b {} first.state)
    guard (done.status == .returned)
    return done.state

def moveFrame (s : Makoto.S1.Frame) (site dst src : Nat) : Option Makoto.S1.Frame :=
  (execute ⟨10,site⟩ s (.bind dst (.use (.move src)))).toOption

def unwrap (p : Schema.Program) (b : Raw.Budget) (q : Node obs) (k : Tasks.Kind) :
    Option (Node obs × Option Raw.Full.Value) := do
  let i := optionSlot k
  guard ((store q).locals[i]? == some Raw.Full.empty)
  let (v,s) ← Makoto.S1.operand q.aux (.move i)
  let pat := Switch.Pattern.bind 1 [some (i+2)]
  if Switch.acceptsPattern pat v then
    guard (hole q (i+2) && hole q (i+1) && hole q (i+3))
    let t ← Switch.install (.move i) pat v s
    let payload ← t (i+2)
    guard (localKind k payload)
    let ctrl ← unwrapPath p b q k true
    let u ← moveFrame t (match k with | .mutex => 15 | .atomic => 21) (i+1) (i+2)
    let out ← moveFrame u (match k with | .mutex => 17 | .atomic => 24) (i+3) (i+1)
    return (⟨ctrl,q.data,out⟩,none)
  else
    guard (Switch.acceptsPattern .none v)
    let t ← Switch.install (.move i) .none v s
    let ctrl ← unwrapPath p b q k false
    let out ← match k with
      | .mutex => some t
      | .atomic => do
        guard ((store q).locals[12]? == some Raw.Full.empty)
        let held ← t 12
        guard (localKind .mutex held)
        dropPlace t ⟨12,[]⟩
    return (⟨ctrl,q.data,out⟩,some (number 2 .U8))

def installed (q : Node obs) (ctrl : Raw.Config Raw.Window) (k : Tasks.Kind) (h : Handle) : Node obs :=
  let i := optionSlot k
  ⟨ctrl,q.data,setSlot (setSlot q.aux i none) (i+3) (some (wrapped h))⟩

def denied (q : Node obs) (ctrl : Raw.Config Raw.Window) (k : Tasks.Kind) : Node obs :=
  let t := setSlot q.aux (optionSlot k) none
  ⟨ctrl,q.data,match k with | .mutex => t | .atomic => setSlot t 12 none⟩

theorem installedSlot (q : Node obs) (ctrl : Raw.Config Raw.Window)
    (k : Tasks.Kind) (h : Handle) :
    (installed q ctrl k h).aux (optionSlot k) = none ∧
    (installed q ctrl k h).aux (optionSlot k + 3) = some (wrapped h) := by
  cases k <;> exact ⟨rfl,rfl⟩

theorem deniedSlot (q : Node obs) (ctrl : Raw.Config Raw.Window) (k : Tasks.Kind) :
    (denied q ctrl k).aux (optionSlot k) = none ∧
    (k = .atomic → (denied q ctrl k).aux 12 = none) := by
  cases k
  · exact ⟨rfl,fun h => by contradiction⟩
  · exact ⟨rfl,fun _ => rfl⟩

end Makoto.S1.HostLive.StaticFlow.CellStep
