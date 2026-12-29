import HostCellEntryCombined

/-! Local conditions for entry before publication. The predicate for
    transferring to the scheduler sees the actual calls, world, cursor
    and stock. It cannot inspect unused host or allocation answers. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

variable {u : Raw.Budget} {z : Raw.Config Raw.Window} {v : HostBox.Memory obs}
    {m : Nat}

namespace Dispatch

variable {stack : Raw.Spine Raw.Window} {out : Transcript.Run obs} {d : HostBox.Change obs}
    {hit : Option (Node obs)}

namespace Rules

open HostReserve.VC (snapshot attach fill strip operation nextAt agree select)
abbrev State := HostReserve.VC.State
abbrev Change := HostReserve.VC.Change
abbrev Goal := HostReserve.VC.Goal Raw.Window
abbrev Continue := HostReserve.VC.Continue Raw.Window

variable {st : State} {rs tail : Machine.Tape obs} {act : X Change}
  {Q : Goal} {J : Continue} {allow : Bool}

def accept (allow : Bool) (Q : Goal) (J : Continue) : Result obs → Prop
  | .ordinary r => HostReserve.VC.accept allow Q r
  | .handoff q => J q.ctrl (snapshot q.data)

def transfer (p : Schema.Program) (obs : Machine.Obs) (b : Raw.Budget)
    (J : Continue) (c : Raw.Config Raw.Window) (st : State) : Prop :=
  (∀ t : Machine.Tape obs, ∃ req, make p b ⟨c,attach st t,fun _ => none⟩ = some req) ∧ J c st

def next (p : Schema.Program) (obs : Machine.Obs) (b : Raw.Budget)
    (allow : Bool) (Q : Goal) (J later : Continue) (c : Raw.Config Raw.Window) (st : State) :
    X Change → Prop
  | .error .invalid => transfer p obs b J c st
  | a => HostReserve.VC.follow Raw.machine p b allow Q later c a

def generate (p : Schema.Program) (f : Func) (obs : Machine.Obs) (b : Raw.Budget)
    (allow : Bool) (Q : Goal) (J : Continue) : Nat → Continue
  | 0 => fun _ _ => allow = true
  | n+1 => fun c st => if spent Raw.machine b c then allow = true else
    ∀ bit, ∀ x : Machine.Choice obs,
      next p obs b allow Q J (generate p f obs b allow Q J n) c st
        (select (operation Raw.machine p f st c.live.stack) bit x)

def fixed (p : Schema.Program) (f : Func) (b : Raw.Budget) (allow : Bool)
    (Q : Goal) (J : Continue) (n : Nat) (o : Heap.Oracle) (rs : Machine.Tape obs) : Continue :=
  fun c st => accept allow Q J (eval p f b o n c (attach st rs))

def all (p : Schema.Program) (f : Func) (obs : Machine.Obs) (b : Raw.Budget)
    (allow : Bool) (Q : Goal) (J : Continue) (n : Nat) (prev : Heap.Oracle) : Continue :=
  fun c st => ∀ o, agree prev o st.next → ∀ rs : Machine.Tape obs,
    fixed p f b allow Q J n o rs c st

theorem invalid {j ticks : Nat} :
    accept allow Q J (choose (boundary p b c (attach st rs)) (.rejected .invalid j ticks)) ↔
      transfer p obs b J c st := by
  let node := fun t => (⟨c,attach st t,fun _ => none⟩ : Node obs)
  change accept allow Q J
    (choose ((make p b (node rs)).bind fun _ => some (node rs)) (.rejected .invalid j ticks)) ↔ _
  have same (t : Machine.Tape obs) : make p b (node t) = make p b (node rs) := rfl
  cases found : make p b (node rs) with
  | none =>
    constructor
    · intro h
      exact nomatch h.1
    · intro h
      obtain ⟨req,made⟩ := h.1 rs
      exact absurd (found.symm.trans made) (by simp)
  | some req =>
    refine ⟨fun ok => ⟨fun t => ⟨req,(same t).trans found⟩,ok⟩,fun h => h.2⟩

theorem priorOk (r : Result obs) : accept allow Q J (prior d r) ↔ accept allow Q J r := by
  cases r with
  | handoff => rfl
  | ordinary r => cases r <;> rfl

#print axioms invalid
#print axioms priorOk

end Rules

end Dispatch

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
