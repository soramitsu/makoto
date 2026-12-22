import BlendSyntax
import ForestDecodePlans

/-! Calls consume two plans each. Loop headers contain the decrement,
two signed conversions, multiplication, addition and the index cast.
Scan Core separately to check their order alongside all guard loads. -/
namespace Makoto.S1.Blend
open Forest (allocPlan binding callSites)

def Code.plans : Code → Nat → Nat → Nat → List (Nat × Mixed.Plan)
  | .done,_,_,_ => []
  | .call g more,n,dst,site =>
    (site,allocPlan n dst) :: (site+11,g.plan dst) :: more.plans n (dst+14) (site+12)
  | .loop _ _ _ body more,n,dst,site =>
    body.plans n (dst+8) (site+10) ++ more.plans n (dst+8+body.slots) (site+10+body.sites)
  | .branch _ _ _ y z more,n,dst,site =>
    y.plans n (dst+4) (site+5) ++ (z.plans n (dst+4+y.slots) (site+5+y.sites) ++
      more.plans n (dst+4+y.slots+z.slots) (site+5+y.sites+z.sites))

def Shape.plans (q : Shape) :=
  q.code.plans q.sizes.length (q.sizes.length+3+q.factors.length) 0

inductive Check where
  | loop (i : Nat)
  | overflow (i : Nat)
  | bounds (i : Nat)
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
    | .If _ y z => checks y ++ checks z
    | .BoundsCheck .. => [.bounds i]
    | .Switch _ arms => armChecks arms
    | .Let _ (.Cast _ _ false) | .Let _ (.Binary .Mul ..) | .Let _ (.Binary .Add ..) | .Let _ (.Binary .Sub ..) =>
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
  | .loop _ _ _ body more,i =>
    [.loop (i+1),.overflow (i+3),.overflow (i+5),.overflow (i+6),.overflow (i+7),
      .overflow (i+8),.overflow (i+9)] ++ body.checksAt (i+10) ++ more.checksAt (i+10+body.sites)
  | .branch _ _ _ y z more,i =>
    [.overflow i,.bounds (i+1)] ++ y.checksAt (i+5) ++ z.checksAt (i+5+y.sites) ++
      more.checksAt (i+5+y.sites+z.sites)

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

end Makoto.S1.Blend
