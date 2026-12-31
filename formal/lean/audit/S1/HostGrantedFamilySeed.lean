import HostGrantedFamilyWalk
import HostGrantedReach

/-! Derive the initial two live cells from the original handoff
    with exactly two successful allocation answers. The reserve
    for later workers can be chosen after the scheduler path. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

def installs : List Sweep.Change :=
  [.allocate 9 (.Move 0),.bind 9 12,.allocate 14 (.Move 1),.bind 14 17]

def shape : List Sweep.Change → Bool
  | [.allocate 9 (.Move 0),.bind 9 12,.allocate 14 (.Move 1),.bind 14 17] => true
  | _ => false

theorem recognized {cs : List Sweep.Change} (h : shape cs = true) : cs = installs := by
  unfold shape at h
  split at h <;> first | rfl | contradiction

theorem install (extra : Nat) (both : Both o) :
    Sweep.applyAll o (fresh extra) installs = some (ledger extra []) := by
  apply applyPaid both
  unfold fresh ledger data
  rw [Nat.add_comm 16 (2*extra),Nat.add_comm 18 (2*extra)]
  let pad := List.replicate (2*extra+16) Raw.Full.empty
  let a : Store := ⟨unit::unit::pad,[],[]⟩
  let b : Store := ⟨Raw.Full.empty::unit::pad,[],[]⟩
  let c : Store := ⟨Raw.Full.empty::Raw.Full.empty::pad,[],[]⟩
  let s : SharedHeap.State := ⟨⟨a,0,[101,102]⟩,[]⟩
  let v : SharedHeap.State := ⟨⟨b,1,[102]⟩,[row false []]⟩
  have first : readOperand s.data.store (.Move 0) = some (unit,b) := by
    have eq : a.replace 0 Raw.Full.empty = some b := by simp [Store.replace,a,b,guard]
    change readOperand a _ = _
    rw [readOperand,eq]
    simp [load,locate,Raw.Full.resolve,Raw.Full.get,guard,Raw.Full.unit,Value.live,Value.every,filled,a,b]
  have second : readOperand v.data.store (.Move 1) = some (unit,c) := by
    have eq : b.replace 1 Raw.Full.empty = some c := by simp [Store.replace,b,c,guard]
    change readOperand b _ = _
    rw [readOperand,eq]
    simp [load,locate,Raw.Full.resolve,Raw.Full.get,guard,Raw.Full.unit,Value.live,Value.every,filled,b,c]
  have one : Sweep.adjust grant s (.allocate 9 (.Move 0)) =
      some (SharedHeap.drawn s 9 unit b 101 [102]) := by
    rw [Sweep.adjust,SharedHeap.allocate,first]
    rfl
  have two : Sweep.adjust grant v (.allocate 14 (.Move 1)) =
      some (SharedHeap.drawn v 14 unit c 102 []) := by
    rw [Sweep.adjust,SharedHeap.allocate,second]
    rfl
  change Grant.paid s installs = _
  rw [installs,Grant.paid,one]
  change Grant.paid v [.allocate 14 (.Move 1),.bind 14 17] = _
  rw [Grant.paid,two]
  rfl

theorem append {s : SharedHeap.State} (xs ys : List Sweep.Change) :
    Sweep.applyAll o s (xs ++ ys) =
      (Sweep.applyAll o s xs).bind (fun z => Sweep.applyAll o z ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,Sweep.applyAll,Sweep.applyAll]
    cases Sweep.adjust o s x with
    | none => rfl
    | some z => exact ih

def preload (m : Mutex.Machine) : Mutex.Table → Choices → Option (Mutex.Table × List Sweep.Change)
  | r,[] => some (r,[])
  | r,d::ds => do
    let .running t ← execute m (.running r) [d] | none
    let (u,k) ← preload m t ds
    return (u,policy.changes r t ++ k)

theorem reached {ds : Choices} {cs : List Sweep.Change} {a s z : SharedHeap.State}
    (ran : preload m r ds = some (t,cs))
    (prefixRun : Sweep.Track m policy o 10 q a (.running r) s)
    (paid : Sweep.applyAll o s cs = some z) :
    Sweep.Track m policy o 10 q a (.running t) z := by
  induction ds generalizing r s cs with
  | nil => cases ran;cases paid;exact prefixRun
  | cons d ds ih =>
    rw [preload] at ran
    obtain ⟨x,hit,rest⟩ := Option.bind_eq_some_iff.mp ran
    cases x with
    | exit | fault => contradiction
    | running v =>
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at rest
      obtain ⟨_,ys,more,rfl,rfl⟩ := rest
      rw [append] at paid
      obtain ⟨_,one,left⟩ := Option.bind_eq_some_iff.mp paid
      exact ih more (.next prefixRun (single hit) one) left

#print axioms recognized
#print axioms install
#print axioms append
#print axioms reached
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
