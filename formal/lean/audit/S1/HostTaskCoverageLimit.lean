import HostTaskCoverageReplay

/-! The original Echo setup and race driver at the 64-step parent
    budget. Nine selections run the two constructor sequences, the
    ordinary accept, the fork and its reply. Inspect the selected
    parent at the next action, preserving both possible pool sizes. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {p : Schema.Program} {f : Func} {obs : Machine.Obs}
    {a : HostBox.Request obs} {q : Node obs} {rest : Driver obs}
    {bs : List UInt8} {why : Raw.Full.Fault} {limit : Bool}
    {input : HostReserve.VC.Input} {o : Heap.Oracle} {tape : Machine.Tape obs}

namespace EchoLimit
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
open Mutex.Accept
variable {yes : Bool}

abbrev fixedInput := HostReserve.VC.Package.Echo.Parent.request

def residual (p : Schema.Program) : Mutex.Machine :=
  Echo.choices p (Race.system p fixedInput.tape grant)

def turns (yes : Bool) : List (Nat × Bool) :=
  List.replicate 7 (1,false) ++ [(1,yes),(1,false)]

def check (bs : List UInt8) (p : Schema.Program) (yes : Bool) : Bool :=
  match observe bs p fixedInput (residual p) (turns yes) with
  | some (.running r) =>
    match r.tasks.read 1 with
    | some (.live 10 v) =>
      v.ctrl.ticks == root.budget.steps && spent Raw.machine root.budget v.ctrl &&
      r.tasks.next == (if yes then 3 else 2) && (r.tasks.read 2).isSome == yes &&
        match (machine p root.budget grant (residual p)).dispatch v with
        | .fault .limit => true
        | _ => false
    | _ => false
  | _ => false

structure Cut (bs : List UInt8) (p : Schema.Program) (yes : Bool) : Prop where
  reached : ∃ q r v, Dispatch.read bs fixedInput = .handoff q ∧
    Tasks.Reachable (machine p root.budget grant (residual p))
      (Tasks.initial 10 q) (.running r) ∧
    r.tasks.read 1 = some (.live 10 v) ∧
    v.ctrl.ticks = root.budget.steps ∧ spent Raw.machine root.budget v.ctrl = true ∧
    r.tasks.next = (if yes then 3 else 2) ∧ (r.tasks.read 2).isSome = yes ∧
    (machine p root.budget grant (residual p)).dispatch v = .fault .limit

theorem cut (ok : check bs p yes = true) : Cut bs p yes := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i r seen
  split at ok <;> try contradiction
  rename_i v active
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨time,spentAt⟩,size⟩,worker⟩,bad⟩ := ok
  split at bad <;> try contradiction
  rename_i hit
  unfold observe at seen
  split at seen <;> try contradiction
  exact ⟨_,_,_,by assumption,replayed seen .refl,active,time,spentAt,size,worker,hit⟩

theorem Cut.failed (h : Cut bs p yes) : FailedRun bs p fixedInput (residual p) .limit := by
  obtain ⟨q,r,v,start,ran,active,_,_,_,_,fault⟩ := h.reached
  exact failedAction start ran active fault

def inspect (bs : List UInt8) : Option Schema.Program := do
  let p ← EchoLock.decode bs
  let f ← p.fns[10]?
  guard (p.package == "echo" && p.entry == some 10 && f.params.isEmpty &&
    f.requires.isEmpty && f.body.isSome && f.mayDiverge)
  guard (check bs p false && check bs p true)
  return p

theorem inspected (ok : inspect bs = some p) :
    Raw.decodeAll bs = some p ∧ (∀ yes, Cut bs p yes) ∧
      ∃ f body, p.fns[10]? = some f ∧ f.body = some body ∧ f.params = [] ∧
        f.requires = [] ∧ f.mayDiverge = true := by
  simp only [inspect,EchoLock.decodeExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Bool.and_eq_true,List.isEmpty_iff,Option.isSome_iff_exists,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨z,dec,g,slot,_,⟨⟨⟨⟨_,params⟩,req⟩,body,present⟩,flag⟩,_,⟨deny,allow⟩,rfl⟩ := ok
  exact ⟨dec,fun yes => by cases yes;exact cut deny;exact cut allow,
    g,body,slot,present,params,req,flag⟩

#print axioms cut
#print axioms Cut.failed
#print axioms inspected
end EchoLimit
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage
