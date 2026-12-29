import HostTaskEchoCustody

/-! Check the next launch after a successful accept. A refused
    spawn leaves a copied error record, close result and counter
    word. A granted spawn has consumed its result and task right. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Mutex (Start generic)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget}
    {q u w : Start} {m : Driver emptyObs} {o : Heap.Oracle}
    {j : Post.Task} {stop final : Post.Config} {ops : List Nat}

open Worker.Joint.Single (cells)

namespace Again
variable {x : Int} {c t : Start} {worker : Raw.Budget} {r : Mutex.Table}


def receipts (q : Start) : Bool :=
  let v := (store q).locals
  match v[40]?,v[42]? with
  | some (Raw.Full.Value.node (.number closed .I64) []),some (Raw.Full.Value.node (.number old .U64) []) =>
    Raw.Data.inRange .I64 closed && Raw.Data.inRange .U64 old && v[40]? == v[41]? &&
      v[42]? == v[43]?
  | _,_ => false

def second (q : Start) : Bool :=
  sharedFrame q && poll q 2 && sharedCopy q && atLoop q 10 q.ctrl.ticks &&
    (q.aux 37).isNone &&
    match q.aux 38 with
    | none => q.ctrl.ticks == 79 && q.data.host.world.history.length == 5 &&
        [40,41,42,43].all (hole q)
    | some (.record 3 []) => q.ctrl.ticks == 83 && q.data.host.world.history.length == 6 &&
        receipts q
    | _ => false

theorem previous (ok : second q = true) (free : Separate q) :
    poll q 2 = true ∧ sharedCopy q = true ∧
      ((q.ctrl.ticks = 79 ∧ q.data.host.world.history.length = 5 ∧
        q.aux = (Post.released (some 2)).slots) ∨
      (q.ctrl.ticks = 83 ∧ q.data.host.world.history.length = 6 ∧
        q.aux = (Post.released none).slots ∧ receipts q = true)) := by
  simp only [second,Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨⟨⟨shared,count⟩,copy⟩,_⟩,left⟩,ok⟩ := ok
  refine ⟨count,copy,?_⟩
  split at ok <;> try contradiction
  · rename_i right
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    left
    refine ⟨ok.1.1,ok.1.2,?_⟩
    obtain ⟨mu,atom,_⟩ := roots shared
    funext i
    by_cases a : i = 12
    · subst i; exact mu
    by_cases b : i = 17
    · subst i; exact atom
    by_cases c : i = 37
    · subst i; exact left
    by_cases d : i = 38
    · subst i; exact right
    rw [cleared shared free _ a b c d]
    simp [Post.released,Post.source,Mutex.Accept.fixed,EchoShared.install,
      setSlot,Mutex.prior,a,b]
  · rename_i right
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    exact .inr ⟨ok.1.1,ok.1.2,exactSlots (j := none) shared free left right,ok.2⟩

def refork (p : Schema.Program) (o : Heap.Oracle) (b : Raw.Budget) (q : Start) :
    Option (Start × Start) := do
  guard (second q)
  let x ← Relay.Entry.Socket.descriptor q
  let f ← p.fns[10]?
  let z ← route p b q EchoShared.launch
  guard (z.ctrl.ticks == q.ctrl.ticks + 5 && hole z 35)
  let src ← parentSlots q
  let (n,one) ← EchoShared.putCopy o q.data.next 12 31 32 src.slots
  let (m,two) ← EchoShared.putCopy o n 17 33 34 one
  guard (m = q.data.next)
  let a ← HostSpawn.Decoded.request f {src with slots := two} 35 14 EchoParent.captures
  let (child,_) ← Relay.run p a 4 7 (Relay.echo cells x 0) root.budget z
  return (z,child)

#print axioms previous
end Again
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
