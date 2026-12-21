import WeightedSyntax
import GridDecodePlans

/-! The final index operands are the local copy of the decremented
counter and its accumulated sum, three positions apart. Boolean
temporaries occupy slots even when their branch is skipped. -/
namespace Makoto.S1.Weighted
open Forest (allocPlan binding callSites)

def source (e : Grid.Index) (r d : Nat) := e.source (r+7*d-3)

theorem source_slots (e : Grid.Index) (r d : Nat) (pos : 0 < d) :
    source e r d = if e.inner then r+7*d+3 else r+7*d := by
  unfold source Grid.Index.source
  split <;> omega

def Shape.plans (q : Shape) : List (Nat × Mixed.Plan) :=
  let r := q.sizes.length
  let d := q.layers.length
  let y := r+4+7*d+q.guard.slots
  let z := r+18+7*d+q.guard.slots
  [(2+9*d+q.guard.sites,allocPlan r y),(13+9*d+q.guard.sites,q.yes.plan y),
   (14+9*d+q.guard.sites,allocPlan r z),(25+9*d+q.guard.sites,q.no.plan z)]

-- This second traversal records the sites producing obligations outside
-- the allocator switches. The ranges inside a switch belong to its call
-- plan. Neither the slot numbering nor a predicted loop depth is input.
inductive Check where
  | loop (i : Nat)
  | overflow (i : Nat)
  | bounds (i : Nat)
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
    | .If _ yes no => checks yes ++ checks no
    | .Let _ (.Binary .Mul ..) | .Let _ (.Binary .Add ..) | .Let _ (.Binary .Sub ..) =>
      [.overflow i]
    | .BoundsCheck .. => [.bounds i]
    | _ => []
  termination_by structural k => k
end

def controlSites (p : Schema.Program) : List Check :=
  checks (((p.fns[6]?).bind (·.body)).getD [])

def Guard.checksAt : Guard → Nat → List Check
  | .cmp ..,i => [.overflow i,.bounds (i+1),.overflow (i+3),.bounds (i+4)]
  | .neg a,i => a.checksAt i
  | .join either a b,i =>
    a.checksAt i ++ b.checksAt (i+a.sites+(if either then 2 else 1))

def controls (g : Guard) : Nat → List Layer → List Check
  | d,[] => g.checksAt (d*9+1)
  | d,_::ds => [.loop (d*9+2),.overflow (d*9+4),.overflow (d*9+7),
    .overflow (d*9+8),.overflow (d*9+9)] ++ controls g (d+1) ds

def Connected (p : Schema.Program) (q : Shape) :=
  (callSites p).map (fun s => (s.site,binding p s)) =
    q.plans.map (fun c => (c.1,some c.2)) ∧ controlSites p = controls q.guard 0 q.layers

variable {p : Schema.Program} {q : Shape}

theorem Connected.site {i : Nat} {plan : Mixed.Plan}
    (link : Connected p q) (mem : (i,plan) ∈ q.plans) :
    ∃ s ∈ callSites p, s.site = i ∧ binding p s = some plan := by
  have hit : (i,some plan) ∈ (callSites p).map (fun s => (s.site,binding p s)) := by
    rw [link.1]
    exact List.mem_map.mpr ⟨_,mem,rfl⟩
  obtain ⟨s,found,h⟩ := List.mem_map.mp hit
  exact ⟨s,found,Prod.mk.inj h⟩

theorem Connected.helper (link : Connected p q) (arm : Bool) :
    let d := q.layers.length
    let dst := q.sizes.length + (if arm then 4 else 18) + 7*d + q.guard.slots
    ∃ s ∈ callSites p, s.site = (if arm then 13 else 25) + 9*d + q.guard.sites ∧
      Mixed.atCall p s = some ((if arm then q.yes else q.no).plan dst) := by
  let d := q.layers.length
  let dst := q.sizes.length + (if arm then 4 else 18) + 7*d + q.guard.slots
  have mem : ((if arm then 13 else 25) + 9*d + q.guard.sites,
      (if arm then q.yes else q.no).plan dst) ∈ q.plans := by
    cases arm <;> simp [Shape.plans,dst,d]
  obtain ⟨s,hit,site,h⟩ := link.site mem
  exact ⟨s,hit,site,Forest.ordinary_binding h (by change (5 : Nat) ≠ 8; decide)⟩

end Makoto.S1.Weighted
