import HostProjectedCallsAll
import DataGoalModel

/-! Compute a control bound without an input store or allocation policy.
    Track at most one local known to be false. In particular a reset at
    the end of a loop body survives the uncharged pop and next loop test. -/
namespace Makoto.S1.HostReserve.Projected.Controls
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}

def Holds (s : Store) (hint : Option Nat) : Prop :=
  ∀ i, hint = some i → s.locals[i]? = some (bit false)

def constantSlot : List Arg → Option Nat
  | [] => none
  | .Value (.Const (.Bool false)) :: _ => some 0
  | _ :: xs => (constantSlot xs).map Nat.succ

def pass (p : Schema.Program) (hint : Option Nat) (op : StmtKind) : Option Nat :=
  match op with
  | .Let i (.Use (.Const (.Bool false))) => some i
  | .BoundsCheck dst (.Copy _) _ => hint.filter (· != dst)
  | .Call dst (.Fn j) args _ =>
    match p.fns[j]? with
    | some g =>
      if g.intrinsic.isNone && g.body.isSome then constantSlot args
      else if HostReserve.marked p op && extra op then
        match dst,args with
        | some l,.Mut q::_ => hint.filter fun i => i != l && i != q.localId
        | _,_ => none
      else none
    | none => none
  | _ => none

def carry (p : Schema.Program) (hint : Option Nat) : Spine Window → Option Nat
  | .block x :: _ =>
    match machine.fetch x with
    | some (stmt,_) => pass p hint stmt.kind
    | none => hint
  | .loop _ .head _ :: _ => none
  | _ => hint

def demand (hint : Option Nat) : Schema.Operand → Bool
  | .Const (.Bool false) => false
  | .Copy i => hint != some i
  | _ => true

def arms (hint : Option Nat) : StmtKind → Option Bool
  | .If cond _ _ => some (demand hint cond)
  | .Switch .. => none
  | _ => some false

def choices (hint : Option Nat) : Spine Window → Option Bool
  | .block x :: _ =>
    match machine.fetch x with
    | some (stmt,_) => arms hint stmt.kind
    | none => some false
  | .loop l .head _ :: _ => some (demand hint l.cond)
  | _ => some false

def allowance (c : Config Window) : Budget := ⟨c.ticks+1,c.saved.length+2⟩

def next (p : Schema.Program) (c : Config Window) (take : Bool) :=
  Raw.step machine p (allowance c) {condition := take} c

abbrev Walk := Config Window → Option Nat → Option Nat

def continuation (p : Schema.Program) (c : Config Window)
    (hint : Option Nat) (walk : Walk) (take : Bool) : Option Nat :=
  let e := next p c take
  match e.status with
  | .running => walk e.state (carry p hint c.live.stack)
  | .returned => some 0
  | _ => none

def price (p : Schema.Program) : Nat → Walk
  | 0,_,_ => none
  | n+1,c,hint => do
    let ask ← choices hint c.live.stack
    let visit := continuation p c hint (price p n)
    let lo ← visit false
    if ask then return max lo (← visit true) + 1
    else return lo + 1

theorem positive (ok : price p n c hint = some r) :
    0 < r ∧ (choices hint c.live.stack).isSome = true := by
  cases n with
  | zero => contradiction
  | succ n =>
    simp only [price,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨ask,which,lo,_,rest⟩ := ok
    rw [which]
    cases ask
    · cases rest; exact ⟨Nat.zero_lt_succ _,rfl⟩
    simp only [if_true,Option.bind_eq_some_iff] at rest
    obtain ⟨_,_,eq⟩ := rest
    cases eq
    exact ⟨Nat.zero_lt_succ _,rfl⟩

#print axioms positive
end Makoto.S1.HostReserve.Projected.Controls
