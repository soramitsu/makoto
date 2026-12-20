import ForestSyntax
import ChainDecode

/-! Layout of nested fallible calls. The Core traversal enumerates both
arms before the continuation. Source shadows and temporaries occupy
different ordinal spaces but share the same local slot space. -/
namespace Makoto.S1.Forest

def Code.slots : Code → Nat
  | .done => 0
  | .call _ more => 14 + more.slots
  | .branch _ y z more => 1 + y.slots + z.slots + more.slots

def Code.sites : Code → Nat
  | .done => 0
  | .call _ more => 12 + more.sites
  | .branch _ y z more => 2 + y.sites + z.sites + more.sites

def Code.writes (i : Nat) : Code → Bool
  | .done => false
  | .call g more => g.a.root == i || g.c.root == i || more.writes i
  | .branch _ y z more => y.writes i || z.writes i || more.writes i

def cuts (n : Nat) (c : Code) := (List.range n).filter fun i => c.writes i

theorem mem_cuts {n i : Nat} {c : Code} :
    i ∈ cuts n c ↔ i < n ∧ c.writes i = true := by
  simp [cuts]

theorem cuts_nodup (n : Nat) (c : Code) : (cuts n c).Nodup :=
  List.nodup_range.filter _

def Call.plan (g : Call) (dst : Nat) : Mixed.Plan :=
  ⟨5,none,[(3,.move (dst+1))],
    [⟨0,⟨g.a.root,[.range (dst+4) (dst+5)]⟩,true,true⟩,
     ⟨1,⟨g.b.root,[.range (dst+8) (dst+9)]⟩,false,true⟩,
     ⟨2,⟨g.c.root,[.range (dst+12) (dst+13)]⟩,true,true⟩],[]⟩

def allocPlan (n dst : Nat) : Mixed.Plan := ⟨8,some dst,[(0,.copy (n+1))],[],[]⟩

def recPlan (n : Nat) : Mixed.Plan :=
  ⟨6,none,[(n,.copy (n+3)),(n+1,.copy (n+1))],
    (List.range n).map (fun i => ⟨i,⟨i,[]⟩,true,false⟩),[]⟩

def Code.plans : Code → Nat → Nat → Nat → List (Nat × Mixed.Plan)
  | .done,_,_,_ => []
  | .call g more,n,dst,site =>
    (site,allocPlan n dst) :: (site+11,g.plan dst) :: more.plans n (dst+14) (site+12)
  | .branch _ y z more,n,dst,site =>
    y.plans n (dst+1) (site+2) ++ z.plans n (dst+1+y.slots) (site+2+y.sites) ++
      more.plans n (dst+1+y.slots+z.slots) (site+2+y.sites+z.sites)

def Shape.plans (q : Shape) :=
  let n := q.sizes.length
  match q.form with
  | .straight _ => q.code.plans n (n+2) 0
  | .loop .. => q.code.plans n (n+5) 5
  | .recur _ => q.code.plans n (n+4) 3 ++ [(3+q.code.sites,recPlan n)]

-- A fresh condition temporary at every guard lets the local count
-- bound the traversal depth. The extra levels cover the outer control
-- and the allocation switch. The independent decoder checks this layout.
private def collect : Nat → List Schema.Stmt → List Schema.Stmt
  | 0,_ => []
  | fuel+1,body => body.flatMap fun s => match s.kind with
    | .Call .. => [s]
    | .If _ yes no => collect fuel yes ++ collect fuel no
    | .While head _ _ _ code _ => collect fuel head ++ collect fuel code
    | .Switch _ arms => arms.flatMap fun a => collect fuel a.body
    | _ => []

def callSites (p : Schema.Program) : List Schema.Stmt :=
  match p.fns[6]? with
  | some f => collect (f.locals.length+3) (f.body.getD [])
  | none => []

def binding (p : Schema.Program) (s : Schema.Stmt) : Option Mixed.Plan :=
  match s.kind with
  | .Call (some dst) (.Fn 8) [.Value (.Copy x)] [] => do
    guard (Cross.allocator (← p.fns[8]?))
    return ⟨8,some dst,[(0,.copy x)],[],[]⟩
  | _ => Mixed.atCall p s

def Connected (p : Schema.Program) (q : Shape) :=
  (callSites p).map (fun s => (s.site,binding p s)) =
    q.plans.map (fun c => (c.1,some c.2))

theorem Connected.site {p : Schema.Program} {q : Shape} {i : Nat} {plan : Mixed.Plan}
    (link : Connected p q) (mem : (i,plan) ∈ q.plans) :
    ∃ s ∈ callSites p, s.site = i ∧ binding p s = some plan := by
  have hit : (i,some plan) ∈ (callSites p).map (fun s => (s.site,binding p s)) := by
    rw [link]
    exact List.mem_map.mpr ⟨_,mem,rfl⟩
  obtain ⟨s,found,h⟩ := List.mem_map.mp hit
  exact ⟨s,found,Prod.mk.inj h⟩

theorem ordinary_binding {p : Schema.Program} {s : Schema.Stmt} {plan : Mixed.Plan}
    (ok : binding p s = some plan) (ordinary : plan.id ≠ 8) :
    Mixed.atCall p s = some plan := by
  unfold binding at ok
  split at ok
  · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp eq
    cases Option.some.inj result
    exact False.elim (ordinary rfl)
  · exact ok

theorem Connected.recursive {p : Schema.Program} {q : Shape} {l : Nat}
    (link : Connected p q) (form : q.form = .recur l) :
    ∃ s ∈ callSites p, s.site = 3+q.code.sites ∧
      Mixed.atCall p s = some (recPlan q.sizes.length) := by
  have mem : (3+q.code.sites,recPlan q.sizes.length) ∈ q.plans := by simp [Shape.plans,form]
  obtain ⟨s,hit,site,h⟩ := link.site mem
  exact ⟨s,hit,site,ordinary_binding h (by change (6 : Nat) ≠ 8; decide)⟩

end Makoto.S1.Forest
