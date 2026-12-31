import HostGrantedWindow
import HostSettlementEcho

/-! Retain both original constructor requests. Open the second
    wrapper when the atomic option is consumed. A successful spawn
    needs one alias per live wrapper in the child. A completed
    worker returns no wrappers, so drop both of its aliases.
    Keep failed spawns and ordinary parent steps neutral. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open Tasks.Selection.Terminal.Search
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

def fresh (extra : Nat) : SharedHeap.State :=
  ⟨⟨⟨[Raw.Full.unit,Raw.Full.unit] ++ List.replicate (16+2*extra) Raw.Full.empty,[],[]⟩,
    0,[101,102]⟩,[]⟩

def waiting (r : Denial.Pool) : Bool :=
  match r.tasks.read 1 with
  | some (.live 10 q) => (q.aux 14).isSome
  | _ => false

def aliases (i : Nat) : List Sweep.Change :=
  [.clone 12 (18+2*(i-2)),.clone 17 (19+2*(i-2))]

def relinquish (i : Nat) : List Sweep.Change :=
  [.drop (18+2*(i-2)),.drop (19+2*(i-2))]

def changes (r z : Denial.Pool) :=
  let setup := Denial.rules.changes r z
  let bind : List Sweep.Change := if waiting r && !waiting z then [.bind 14 17] else []
  let hired := if z.tasks.next == r.tasks.next+1 then aliases r.tasks.next else []
  let returned := (List.range r.tasks.next).flatMap fun i =>
    match r.tasks.read i,z.tasks.read i with
    | some (.live 14 _),some (.done 14 _) => relinquish i
    | _,_ => []
  setup ++ bind ++ hired ++ returned

def policy : Sweep.Policy (Node emptyObs) Raw.Full.Value :=
  {Denial.rules with changes}

theorem valid (extra : Nat) : SharedHeap.Good (fresh extra) := by
  have blank (k : Nat) : (List.replicate k Raw.Full.empty).flatMap Value.owners = [] := by
    induction k with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.flatMap_cons,ih];simp [Raw.Full.empty,Value.owners,Kind.owns]
  refine ⟨?_,?_,?_⟩
  · simp [fresh,SharedHeap.State.books,Store.inventory,Store.ids,Raw.Full.unit,
      blank,Raw.Full.Value.owners,Raw.Full.Kind.owns]
  · exact List.nodup_nil
  · intro i hi; contradiction

theorem distinct (i : Nat) : 18+2*(i-2) ≠ 19+2*(i-2) := by omega

theorem exclusive {i j : Nat} (low : 2 ≤ i) (earlier : i < j) :
    19+2*(i-2) < 18+2*(j-2) := by omega

#print axioms valid
#print axioms distinct
#print axioms exclusive
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant
