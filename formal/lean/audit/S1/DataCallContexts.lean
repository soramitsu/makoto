import DataCallClauses

/-! From a finite table of symbolic call contexts to every prefix of
    every run from an accepted entry. The contexts must be established
    and preserved independently of permission to execute a call. -/
namespace Makoto.S1.Raw.Full.Calls.Separation
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000

structure Point where
  caller : Nat
  site : Nat
  target : Nat
  args : List Arg
  sym : Sym
  rows : List Term

variable [Meaning] {p : Program} {f : Func} {b : Budget} {c z : Config Window}
  {s t : State} {M : Nat → Nat} {points : List Point} {fid k n : Nat} {args : List Value}

/-- The context denotes a concrete store. A symbolic fact on a row
    cannot justify itself unless the invariant also establishes it. -/
def Point.Describes (a : Point) (p : Program) (f : Func) (m : Store) : Prop :=
  Initialized f a.sym m ∧ ∃ ℓ ρ, Goal.Holds p f ℓ ρ a.sym m ∧
    ∀ v ∈ a.sym.binders, Fit p false v.ty (ρ v.name)

/-- Check the static row list against the declarations and interpret
    the entire precondition of a demanding intrinsic in this context. -/
def Point.Valid (a : Point) (p : Program) : Prop :=
  ∃ f g, p.fns[a.caller]? = some f ∧ p.fns[a.target]? = some g ∧
    generate f a.sym a.args = some a.rows ∧
    (∀ ρ, (∀ v ∈ a.sym.binders, Fit p false v.ty (ρ v.name)) →
      (∀ h ∈ a.sym.facts, h.holds p ρ) → ∀ r ∈ a.rows, r.holds p ρ) ∧
    ∀ m, a.Describes p f m → Clauses p g m a.args

/-- The call about to execute must match the caller, site, callee,
    entire argument list and symbolic context of a checked row. -/
def Located (points : List Point) (p : Program) (c : Config Window) (s : State) : Prop :=
  ∀ w k x next dst i xs ghosts f g, c.live.stack = .block w::k → machine.fetch w = some (x,next) →
    x.kind = .Call dst (.Fn i) xs ghosts → p.fns[s.live.fid]? = some f → p.fns[i]? = some g →
    ∃ a ∈ points, a.caller = s.live.fid ∧ a.site = x.site ∧ a.target = i ∧ a.args = xs ∧
      a.Describes p f s.live.store

theorem owes (checked : ∀ a ∈ points, Point.Valid a p)
    (inv : Inv places p M c s) (atCall : Located points p c s) : Owes Sound p c s := by
  intro w k x next dst i xs ghosts f g top found kind here fn
  obtain ⟨a,mem,caller,_,target,rfl,desc⟩ := atCall w k x next dst i xs ghosts f g top found kind here fn
  obtain ⟨f',g',src,dst',made,rows,pre⟩ := checked a mem
  rw [caller,here] at src
  rw [target,fn] at dst'
  cases src
  cases dst'
  refine sound inv top found kind here fn ?_ (pre _ desc)
  obtain ⟨ready,_,_,holds,binders⟩ := desc
  exact (exactRows holds ready made).mp (rows _ binders holds.facts)

/-- An inductive invariant is enough. Only the initial store and a
    single running step occur in its proof obligations. -/
structure Tracks (points : List Point) (p : Program) (f : Func) (b : Budget)
    (c : Config Window) (s : State) where
  predicate : Config Window → State → Prop
  initial : predicate c s
  locate : ∀ {z t}, predicate z t → Located points p z t
  preserve : ∀ {z t d}, predicate z t → Go machine engine p f b z t d →
    predicate (step machine p b d.advice z).state d.data

theorem obliged (ok : accepts places p = true) (checked : ∀ a ∈ points, Point.Valid a p)
    (inv : Inv places p M c s) (both : Synced b c s) (tracks : Tracks points p f b c s) :
    Obliged Sound p f b c s := by
  intro k z t path
  induction path with
  | here => exact owes checked inv (tracks.locate tracks.initial)
  | @more n c z s t d go later ih =>
    have atCall := owes checked inv (tracks.locate tracks.initial)
    have next := advance placesLend (checkedAll ok) inv both atCall (unspent (.inl go.2.2.1)) (h := f)
    rw [go.1] at next
    rcases next.2 with ⟨_,_,inv⟩ | ⟨done,_⟩
    · exact ih inv (synced both go)
        ⟨tracks.predicate,tracks.preserve tracks.initial go,tracks.locate,tracks.preserve⟩
    · rw [go.2.2.1] at done; contradiction

theorem fromBytes {bytes : List UInt8} {code : Block}
    (read : decodeAt k bytes = some p) (ok : accepts places p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (good : Static.Admissible p f args)
    (checked : ∀ a ∈ points, Point.Valid a p)
    (tracks : ∀ c m, Begins p fid args b f c m → Tracks points p f b c (boot f fid m b)) :
    (∀ q, Represents bytes q ↔ q = p) ∧
    ((∃ out, entryAt k bytes fid args b n = .success out ∧ Ensures p fid args b n out ∧ Lengths p f args out) ∨
    ∃ why i ticks, entryAt k bytes fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  refine ⟨uniqueAt read,placesFromBytesAt read ok index body good ?_⟩
  intro c m begins
  exact obliged ok checked (entered (ofAccepts ok begins.2.1 begins.2.2.1) begins)
    (bootSynced begins.1 begins.2.2.1) (tracks c m begins)

#print axioms owes
#print axioms obliged
#print axioms fromBytes
end Makoto.S1.Raw.Full.Calls.Separation
