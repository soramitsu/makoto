import InterleaveSyntax
import ForestDecodePlans

/-! Split static plans before each nested body and resume at the first
slot and site beyond it. Separately, walk the actual Core statements
for arithmetic, range, loop and helper obligations in preorder. -/
namespace Makoto.S1.Interleave
open Forest (allocPlan binding callSites)

def Code.plans : Code → Nat → Nat → Nat → List (Nat × Mixed.Plan)
  | .done,_,_,_ => []
  | .call g more,n,dst,site =>
    (site,allocPlan n dst) :: (site+11,g.plan dst) :: more.plans n (dst+14) (site+12)
  | .loop _ _ acc body more,n,dst,site =>
    body.plans n (dst+4+acc.toNat) (site+6+acc.toNat) ++ more.plans n (dst+4+acc.toNat+body.slots) (site+6+acc.toNat+body.sites)

def Shape.plans (q : Shape) :=
  q.code.plans q.sizes.length (q.sizes.length+4) 0

inductive Check where
  | loop (i : Nat)
  | overflow (i : Nat)
  | range (i : Nat)
  | helper (i : Nat)
  deriving DecidableEq

mutual
  def checks : List Schema.Stmt → List Check
    | [] => []
    | s::ss => stmtChecks s ++ checks ss
  termination_by structural xs => xs

  private def stmtChecks : Schema.Stmt → List Check
    | ⟨kind,i,_⟩ => kindChecks i kind
  termination_by structural s => s

  private def kindChecks (i : Nat) : Schema.StmtKind → List Check
    | .While head _ _ _ body _ => .loop i :: (checks head ++ checks body)
    | .Switch _ arms => armChecks arms
    | .Let _ (.Binary .Mul ..) | .Let _ (.Binary .Add ..) | .Let _ (.Binary .Sub ..) =>
      [.overflow i]
    | .RangeCheck .. => [.range i]
    | .Call none (.Fn 5) .. => [.helper i]
    | _ => []
  termination_by structural k => k

  private def armChecks : List Schema.SwitchArm → List Check
    | [] => []
    | ⟨_,body⟩::rest => checks body ++ armChecks rest
  termination_by structural xs => xs
end

def bodySites (p : Schema.Program) : List Check :=
  checks (((p.fns[6]?).bind (·.body)).getD [])

def argChecks (i : Nat) : List Check := [.overflow i,.overflow (i+1),.range (i+2)]

def Code.checksAt : Code → Nat → List Check
  | .done,_ => []
  | .call _ more,i =>
    argChecks (i+2) ++ argChecks (i+5) ++ argChecks (i+8) ++ [.helper (i+11)] ++
      more.checksAt (i+12)
  | .loop _ _ acc body more,i =>
    [.loop (i+1),.overflow (i+3),.overflow (i+5)] ++ (if acc then [.overflow (i+6)] else []) ++
      body.checksAt (i+6+acc.toNat) ++
      more.checksAt (i+6+acc.toNat+body.sites)

def Connected (p : Schema.Program) (q : Shape) :=
  (callSites p).map (fun s => (s.site,binding p s)) =
    q.plans.map (fun c => (c.1,some c.2)) ∧ bodySites p = q.code.checksAt 0

variable {p : Schema.Program} {q : Shape}

theorem Connected.site {i : Nat} {plan : Mixed.Plan}
    (link : Connected p q) (mem : (i,plan) ∈ q.plans) :
    ∃ s ∈ callSites p, s.site = i ∧ binding p s = some plan := by
  have hit : (i,some plan) ∈ (callSites p).map (fun s => (s.site,binding p s)) := by
    rw [link.1]
    exact List.mem_map.mpr ⟨_,mem,rfl⟩
  obtain ⟨s,found,h⟩ := List.mem_map.mp hit
  exact ⟨s,found,Prod.mk.inj h⟩

theorem Connected.helper {i dst : Nat} {g : Forest.Call}
    (link : Connected p q) (mem : (i,g.plan dst) ∈ q.plans) :
    ∃ s ∈ callSites p, s.site = i ∧ Mixed.atCall p s = some (g.plan dst) := by
  obtain ⟨s,hit,site,h⟩ := link.site mem
  exact ⟨s,hit,site,Forest.ordinary_binding h (by change (5 : Nat) ≠ 8; decide)⟩

end Makoto.S1.Interleave
