import NestSyntax
import GridDecodePlans

/-! One counter and one running sum per level. The final pair of
slots has the same spacing as the two operands of a Grid index. -/
namespace Makoto.S1.Nest
open Forest (allocPlan binding callSites)

def source (e : Grid.Index) (r d : Nat) := e.source (r+4*d-3)

theorem source_slots (e : Grid.Index) (r d : Nat) (pos : 0 < d) :
    source e r d = if e.inner then r+4*d+3 else r+4*d := by
  unfold source Grid.Index.source
  split <;> omega

def Shape.plans (q : Shape) : List (Nat × Mixed.Plan) :=
  let r := q.sizes.length
  let d := q.layers.length
  let y := r+11+4*d+q.extraSlots
  let z := r+25+4*d+q.extraSlots
  [(9+6*d+q.extraSites,allocPlan r y),(20+6*d+q.extraSites,q.yes.plan y),
   (21+6*d+q.extraSites,allocPlan r z),(32+6*d+q.extraSites,q.no.plan z)]

def Connected (p : Schema.Program) (q : Shape) :=
  (callSites p).map (fun s => (s.site,binding p s)) =
    q.plans.map (fun c => (c.1,some c.2))

variable {p : Schema.Program} {q : Shape}

theorem Connected.site {i : Nat} {plan : Mixed.Plan}
    (link : Connected p q) (mem : (i,plan) ∈ q.plans) :
    ∃ s ∈ callSites p, s.site = i ∧ binding p s = some plan := by
  have hit : (i,some plan) ∈ (callSites p).map (fun s => (s.site,binding p s)) := by
    rw [link]
    exact List.mem_map.mpr ⟨_,mem,rfl⟩
  obtain ⟨s,found,h⟩ := List.mem_map.mp hit
  exact ⟨s,found,Prod.mk.inj h⟩

theorem Connected.helper (link : Connected p q) (arm : Bool) :
    let d := q.layers.length
    let dst := q.sizes.length + (if arm then 11 else 25) + 4*d + q.extraSlots
    ∃ s ∈ callSites p, s.site = (if arm then 20 else 32) + 6*d + q.extraSites ∧
      Mixed.atCall p s = some ((if arm then q.yes else q.no).plan dst) := by
  let d := q.layers.length
  let dst := q.sizes.length + (if arm then 11 else 25) + 4*d + q.extraSlots
  have mem : ((if arm then 20 else 32) + 6*d + q.extraSites,
      (if arm then q.yes else q.no).plan dst) ∈ q.plans := by
    cases arm <;> simp [Shape.plans,dst,d]
  obtain ⟨s,hit,site,h⟩ := link.site mem
  exact ⟨s,hit,site,Forest.ordinary_binding h (by change (5 : Nat) ≠ 8; decide)⟩

end Makoto.S1.Nest
