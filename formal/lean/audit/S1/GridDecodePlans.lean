import GridSyntax
import ForestDecodePlans

/-! Both arms have a separate option and payload. Recover the exact
checked range temporaries and the moved payload at each helper site,
independently of the traversal that collects calls from Core. -/
namespace Makoto.S1.Grid
open Forest (allocPlan binding callSites)

def Index.source (e : Index) (n : Nat) := if e.inner then n+6 else n+3

def Call.writes (g : Call) (i : Nat) := g.a.root == i || g.c.root == i

def Shape.cuts (q : Shape) :=
  (List.range q.sizes.length).filter fun i => q.yes.writes i || q.no.writes i

theorem Shape.mem_cuts {q : Shape} {i : Nat} :
    i ∈ q.cuts ↔ i < q.sizes.length ∧ (q.yes.writes i || q.no.writes i) = true := by
  simp [cuts]

theorem Shape.cuts_nodup (q : Shape) : q.cuts.Nodup := List.nodup_range.filter _

def Call.plan (g : Call) (dst : Nat) : Mixed.Plan :=
  ⟨5,none,[(3,.move (dst+1))],
    [⟨0,⟨g.a.root,[.range (dst+4) (dst+5)]⟩,true,true⟩,
     ⟨1,⟨g.b.root,[.range (dst+8) (dst+9)]⟩,false,true⟩,
     ⟨2,⟨g.c.root,[.range (dst+12) (dst+13)]⟩,true,true⟩],[]⟩

def Shape.plans (q : Shape) : List (Nat × Mixed.Plan) :=
  let n := q.sizes.length
  [(15,allocPlan n (n+13)),(26,q.yes.plan (n+13)),
   (27,allocPlan n (n+27)),(38,q.no.plan (n+27))]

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
    let dst := q.sizes.length + (if arm then 13 else 27)
    ∃ s ∈ callSites p, s.site = (if arm then 26 else 38) ∧
      Mixed.atCall p s = some ((if arm then q.yes else q.no).plan dst) := by
  have mem : ((if arm then 26 else 38),
      (if arm then q.yes else q.no).plan (q.sizes.length + (if arm then 13 else 27))) ∈ q.plans := by
    cases arm <;> simp [Shape.plans]
  obtain ⟨s,hit,site,h⟩ := link.site mem
  exact ⟨s,hit,site,Forest.ordinary_binding h (by change (5 : Nat) ≠ 8; decide)⟩

end Makoto.S1.Grid
