import DataCallLocalPreconditions

/-! Combine disjointness rows and heap rows at an arbitrary reached
    call. The control invariant only supplies a matching symbolic point,
    including the observed vector dimensions. It need not prove any
    heap inequality. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Site extends Point where
  vector : Measures
  required : List Term

variable [Meaning] {p : Program} {f g : Func} {s : State} {c : Config Window}
  {M : Nat → Nat} {a : Site} {sites : List Site} {b : Budget} {i : Nat}

/-- Check the decoded declarations and regenerate both sets of rows.
    For a demanding operation compare the entire parameters and requires
    lists with the published record. -/
def Valid (a : Site) (p : Program) : Prop :=
  Local.Valid a.toPoint p ∧ ∃ f g, p.fns[a.caller]? = some f ∧ p.fns[a.target]? = some g ∧
    ∀ op, opOf g = some op → demands op = true →
      (∃ ty spelling row, Heap.Contracts.record ty spelling op = some row ∧
        row.params = g.params ∧ row.requires = g.requires) ∧
      rows p f g a.sym a.vector op a.args = some a.required ∧
      ∀ r ∈ a.required, (a.sym.raise a.site .precondition r).Valid p

def Describes (a : Site) (p : Program) (f g : Func) (m : Store) : Prop :=
  ∃ ρ, Sim p f ρ a.sym.cur m ∧ (∀ v ∈ a.sym.binders, Fit p false v.ty (ρ v.name)) ∧
    (∀ h ∈ a.sym.facts, h.holds p ρ) ∧
    ∀ op, opOf g = some op → demands op = true → a.vector.Agree p ρ m op a.args

theorem clauses {r : Rule} (inv : Inv r p M c s)
    (here : p.fns[s.live.fid]? = some f) (fn : p.fns[i]? = some g)
    (ok : Valid a p) (caller : a.caller = s.live.fid) (target : a.target = i)
    (desc : Describes a p f g s.live.store) : Clauses p g s.live.store a.args := by
  obtain ⟨_,f',g',src,dst,checked⟩ := ok
  rw [caller,here] at src
  rw [target,fn] at dst
  cases src
  cases dst
  obtain ⟨ρ,sim,binders,facts,agree⟩ := desc
  obtain ⟨_,⟨h,_,stands,good,models,_⟩,_⟩ := inv.both
  cases Option.some.inj (stands.fn.symm.trans here)
  have tracked := firm sim (Static.shaped (functionParts good).2.1 models)
  intro op tag need
  obtain ⟨⟨ty,spelling,row,rec,params,pre⟩,made,proof⟩ := checked op tag need
  refine ⟨⟨_,_,_,rec,pre⟩,?_⟩
  intro vs looks back t c lent asked
  exact (exactClauses tracked rec params pre made (agree op tag need) lent asked).mp
    (fun r mem => proof r mem ρ binders facts)

/-- A context is needed only for a separation duty or a demanding heap
    declaration. Neither branch asks the control invariant for Clauses. -/
def Located (sites : List Site) (p : Program) (c : Config Window) (s : State) : Prop :=
  ∀ w k x next dst i xs ghosts f g, c.live.stack = .block w::k → machine.fetch w = some (x,next) →
    x.kind = .Call dst (.Fn i) xs ghosts → p.fns[s.live.fid]? = some f → p.fns[i]? = some g →
    (duties xs ≠ [] ∨ ∃ op, opOf g = some op ∧ demands op = true) →
      ∃ a ∈ sites, a.caller = s.live.fid ∧ a.site = x.site ∧ a.target = i ∧ a.args = xs ∧
        Describes a p f g s.live.store

theorem owes (checked : ∀ a ∈ sites, Valid a p)
    (inv : Inv places p M c s) (located : Located sites p c s) : Owes Sound p c s := by
  refine Local.owes (points := sites.map Site.toPoint) ?_ inv ?_
  · intro point mem
    obtain ⟨a,hit,rfl⟩ := List.mem_map.mp mem
    exact (checked a hit).1
  intro w k x next dst i xs ghosts f g top found kind here fn
  have use := located w k x next dst i xs ghosts f g top found kind here fn
  constructor
  · intro op tag need
    obtain ⟨a,mem,caller,_,target,rfl,desc⟩ := use (.inr ⟨op,tag,need⟩)
    exact clauses inv here fn (checked a mem) caller target desc op tag need
  · intro duty
    obtain ⟨a,mem,caller,site,target,args,ρ,sim,binders,facts,_⟩ := use (.inl duty)
    exact ⟨a.toPoint,List.mem_map_of_mem mem,caller,site,target,args,ρ,sim,binders,facts⟩

structure Tracks (sites : List Site) (p : Program) (f : Func) (b : Budget)
    (c : Config Window) (s : State) where
  predicate : Config Window → State → Prop
  initial : predicate c s
  locate : ∀ {z t}, predicate z t → Located sites p z t
  preserve : ∀ {z t d}, predicate z t → Go machine engine p f b z t d →
    predicate (step machine p b d.advice z).state d.data

theorem obliged (ok : accepts places p = true) (checked : ∀ a ∈ sites, Valid a p)
    (inv : Inv places p M c s) (both : Synced b c s) (tracks : Tracks sites p f b c s) :
    Obliged Sound p f b c s := by
  intro k z t path
  induction path with
  | here => exact owes checked inv (tracks.locate tracks.initial)
  | @more n c z s t d go later ih =>
    have due := owes checked inv (tracks.locate tracks.initial)
    have next := advance placesLend (checkedAll ok) inv both due (unspent (.inl go.2.2.1)) (h := f)
    rw [go.1] at next
    rcases next.2 with ⟨_,_,inv⟩ | ⟨done,_⟩
    · exact ih inv (synced both go)
        ⟨tracks.predicate,tracks.preserve tracks.initial go,tracks.locate,tracks.preserve⟩
    · rw [go.2.2.1] at done; contradiction

theorem fromBytes {bytes : List UInt8} {code : Block} {fid k n : Nat} {args : List Value}
    (read : decodeAt k bytes = some p) (ok : accepts places p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (good : Static.Admissible p f args)
    (checked : ∀ a ∈ sites, Valid a p)
    (tracks : ∀ c m, Begins p fid args b f c m → Tracks sites p f b c (boot f fid m b)) :
    (∀ q, Represents bytes q ↔ q = p) ∧
    ((∃ out, entryAt k bytes fid args b n = .success out ∧ Ensures p fid args b n out ∧ Lengths p f args out) ∨
    ∃ why i ticks, entryAt k bytes fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  refine ⟨uniqueAt read,placesFromBytesAt read ok index body good ?_⟩
  intro c m begins
  exact obliged ok checked (entered (ofAccepts ok begins.2.1 begins.2.2.1) begins)
    (bootSynced begins.1 begins.2.2.1) (tracks c m begins)

#print axioms clauses
#print axioms owes
#print axioms obliged
#print axioms fromBytes
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre
