import HostCellEntryTotal

/-! Collect every direct call, worker launch and lock callback
    from decoded Core, including both sides of a loop guard. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

inductive Kind where
  | call
  | spawn
  | lock
  deriving DecidableEq

structure Link where
  kind : Kind
  site : Nat
  target : Nat
  deriving DecidableEq

mutual
  def links : List Stmt → List Link
    | [] => []
    | ⟨k,site,_⟩ :: rest => atSite site k ++ links rest
  def atSite (site : Nat) : StmtKind → List Link
    | .Call _ (.Fn j) _ _ => [⟨.call,site,j⟩]
    | .Spawn _ j _ => [⟨.spawn,site,j⟩]
    | .WithLock _ _ j _ => [⟨.lock,site,j⟩]
    | .If _ left right => links left ++ links right
    | .While head _ _ _ body _ => links head ++ links body
    | .Switch _ arms => armLinks arms
    | .Let .. | .BoundsCheck .. | .Assign .. | .Return .. | .Unreachable | .Ghost ..
    | .Break .. | .Continue .. | .VariantCheck .. | .RangeCheck .. | .Drop .. => []
  def armLinks : List SwitchArm → List Link
    | [] => []
    | ⟨_,body⟩ :: rest => links body ++ armLinks rest
end

def edges (f : Func) := links (f.body.getD [])

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {xs : List Stmt} {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}

theorem statement {s : Stmt} (atStmt : s ∈ xs) (present : edge ∈ atSite s.site s.kind) :
    edge ∈ links xs := by
  induction xs with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨k,site,span⟩ := head
    rw [links,List.mem_append]
    rcases List.mem_cons.mp atStmt with rfl|later
    · exact .inl present
    exact .inr (ih later)

theorem caseArm {arms : List SwitchArm} {arm : SwitchArm}
    (mem : arm ∈ arms) (present : edge ∈ links arm.body) :
    edge ∈ armLinks arms := by
  induction arms with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨pattern,body⟩ := head
    rw [armLinks,List.mem_append]
    rcases List.mem_cons.mp mem with rfl|later
    · exact .inl present
    exact .inr (ih later)

#print axioms statement
#print axioms caseArm
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
