import HostTaskGrowthFlow

/-! A second reply may still be represented as a scheduler limit.
    Distinguish that dispatch tag from actual raw clock exhaustion.
    Check task issuance and the previous worker after either decision. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant inputsAt)
open Coverage (replayed)
open Coverage.EchoLimit (fixedInput turns)
variable {yes allow : Bool} {q v : Mutex.Start} {r t : Mutex.Table}


def more (yes allow : Bool) : List (Nat × Bool) :=
  List.replicate (if yes then 1 else 2) (1,false) ++ [(1,allow)]

def endAt (yes : Bool) : Nat := if yes then 84 else 88
def firstFree (yes : Bool) : Nat := if yes then 3 else 2

def inspect (p : Schema.Program) (r : Mutex.Table) (yes allow : Bool) : Bool :=
  match Coverage.execute (current p) (.running r) (more yes allow) with
  | some (.running t) =>
    match t.tasks.read 1 with
    | some (.live 10 v) =>
      v.ctrl.ticks == endAt yes && spent Raw.machine allowance v.ctrl == !yes &&
      r.tasks.next == firstFree yes &&
      t.tasks.next == (if allow then firstFree yes + 1 else firstFree yes) &&
      (t.tasks.read (firstFree yes)).isSome == allow &&
      (t.tasks.read 2).isSome == (yes || allow) &&
      match (current p).dispatch v with
      | .fault .limit => true
      | _ => false
    | _ => false
  | _ => false

structure Second (p : Schema.Program) (r : Mutex.Table) (yes allow : Bool) : Prop where
  arrived : ∃ t v, Tasks.Reachable (current p) (.running r) (.running t) ∧
    t.tasks.read 1 = some (.live 10 v) ∧ v.ctrl.ticks = endAt yes ∧
    spent Raw.machine allowance v.ctrl = !yes ∧
    r.tasks.next = firstFree yes ∧
    t.tasks.next = (if allow then firstFree yes + 1 else firstFree yes) ∧
    (t.tasks.read (firstFree yes)).isSome = allow ∧
    (t.tasks.read 2).isSome = (yes || allow) ∧
    (current p).dispatch v = .fault .limit

theorem checked (ok : inspect p r yes allow = true) : Second p r yes allow := by
  unfold inspect at ok
  split at ok <;> try contradiction
  rename_i t ran
  split at ok <;> try contradiction
  rename_i v live
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨clock,bound⟩,fresh⟩,size⟩,issued⟩,worker⟩,stop⟩ := ok
  split at stop <;> try contradiction
  exact ⟨t,v,replayed ran .refl,live,clock,bound,fresh,size,issued,worker,by assumption⟩

def branch (p : Schema.Program) (q : Mutex.Start) (yes : Bool) : Bool :=
  (common p q yes).any fun r => inspect p r yes false && inspect p r yes true

theorem both (ok : branch p q yes = true) :
    ∃ r, Shared p q r ∧ ∀ allow, Second p r yes allow := by
  obtain ⟨r,hit,good⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨no,granted⟩ := Bool.and_eq_true_iff.mp good
  exact ⟨r,shared hit,fun a => by cases a; exact checked no; exact checked granted⟩


#print axioms checked
#print axioms both
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
