import HostMixedUnresolved

/-! Check the entire function table, including builtins, for the
    possible source and destination slots of a shared wrapper. Current
    entry and auxiliary frame are taken from the actual caller. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8192


namespace Startup.Offset
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Tasks.Transport (Agrees action)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {b : Raw.Budget}
    {q u : Mutex.Start} {k n : Nat} {o : Heap.Oracle} {m d : Mutex.Machine}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {worker : Raw.Budget}


namespace Answers
variable {r : Mutex.Table} {o u : Heap.Oracle} {i tag : Nat} {w : Wrap}
    {start x z : PoolState emptyObs} {rest : Mutex.Machine}


def column (i j : Nat) : Schema.Ty → Bool
  | .Mutex (.Refined t) => i == 10 && j == 8 && t == 2
  | .Option (.Shared (.Mutex (.Refined t))) => i == 10 && j == 9 && t == 2
  | .Atomic (.Int .U64) => i == 10 && j == 13
  | .Option (.Shared (.Atomic (.Int .U64))) => i == 10 && j == 14
  | _ => true

def row (i : Nat) (f : Func) : Bool :=
  if f.effects.contains .Alloc && decide (f.params.length < f.locals.length) then
    (List.range f.locals.length).all fun j => (f.locals[j]?).any fun d => column i j d.ty
  else true

def inspect (p : Schema.Program) : Bool :=
  (List.range p.fns.length).all fun i => (p.fns[i]?).any (row i)

theorem checkedColumn {j : Nat} {d : LocalDecl} (all : inspect p = true)
    (slot : p.fns[i]? = some f) (effect : .Alloc ∈ f.effects)
    (room : f.params.length < f.locals.length) (localAt : f.locals[j]? = some d) :
    column i j d.ty = true := by
  have bound := (List.getElem?_eq_some_iff.mp slot).choose
  have left := (List.getElem?_eq_some_iff.mp localAt).choose
  have ready := List.all_eq_true.mp all i (List.mem_range.mpr bound)
  rw [slot] at ready
  change row i f = true at ready
  have alloc : f.effects.contains .Alloc = true := by simpa using effect
  simp only [row,alloc,room,decide_true,Bool.and_self,ite_true] at ready
  have seen := List.all_eq_true.mp ready j (List.mem_range.mpr left)
  rw [localAt] at seen
  exact seen

def Source (q : Mutex.Start) (w : Wrap) : Prop :=
  q.ctrl.live.fid = 10 ∧ q.data.host.calls.live.fid = 10 ∧
  ((w.src = 8 ∧ w.site.dst = 9 ∧ w.cell.kind = .mutex ∧ w.cell.tag = 2 ∧
       q.aux 8 = some (.mutex w.cell.id)) ∨
   (w.src = 13 ∧ w.site.dst = 14 ∧ w.cell.kind = .atomic ∧
       q.aux 13 = some (.atomic w.cell.id)))

theorem source (all : inspect p = true) (site : wrapper p b q = some w) : Source q w := by
  obtain ⟨f,g,src,_,called,_,effect,left,_,ty,_,_,dest,_⟩ := (verified site).call
  simp only [EchoShared.localTypes,List.all_cons,Bool.and_eq_true,List.all_nil,
    and_true,Option.any_eq_true,decide_eq_true_eq] at dest
  obtain ⟨dst,right,_,out⟩ := dest
  have room := Nat.lt_of_le_of_lt called.localSlot (List.getElem?_eq_some_iff.mp right).choose
  have before := checkedColumn all called.here effect room left
  have after := checkedColumn all called.here effect room right
  rw [out,ty] at after
  rw [ty] at before
  have raw := (verified site).prior
  have same : q.ctrl.live.fid = q.data.host.calls.live.fid :=
    (Clock.wrapFid site (fun _ => true)).symm.trans called.active
  cases kind : w.cell.kind with
  | mutex =>
    simp only [carrier,kind,column,Bool.and_eq_true,beq_iff_eq] at before after
    obtain ⟨⟨entry,src⟩,tag⟩ := before
    rw [SharedCells.raw,kind,src] at raw
    exact ⟨same.trans entry,entry,.inl ⟨src,after.1.2,kind,tag,raw⟩⟩
  | atomic =>
    simp only [carrier,kind,column,Bool.and_eq_true,beq_iff_eq] at before after
    rw [SharedCells.raw,kind,before.2] at raw
    exact ⟨same.trans before.1,before.1,.inr ⟨before.2,after.2,kind,raw⟩⟩

#print axioms checkedColumn
#print axioms source
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
