import DataCallLocalRows
import DataCallContexts

/-! Separation at every reached call. Only a call with a nonempty list
    of duties needs a symbolic row context. An intrinsic's heap clauses
    are a separate obligation even when that list is empty. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable [Meaning] {p : Program} {f : Func} {b : Budget} {c : Config Window}
  {s : State} {M : Nat → Nat} {points : List Point} {fid k n : Nat} {args : List Value}

/-- Regenerate rows in argument order. The binder and fact hypotheses
    remain explicit premises of their validity. -/
def Valid (a : Point) (p : Program) : Prop :=
  ∃ f, p.fns[a.caller]? = some f ∧ generate f a.sym a.args = some a.rows ∧
    ∀ ρ, (∀ v ∈ a.sym.binders, Fit p false v.ty (ρ v.name)) →
      (∀ h ∈ a.sym.facts, h.holds p ρ) → ∀ r ∈ a.rows, r.holds p ρ

/-- No symbolic initialization condition. The store simulation and facts
    must describe the actual pre-call store in the same valuation. -/
def Describes (a : Point) (p : Program) (f : Func) (m : Store) : Prop :=
  ∃ ρ, Sim p f ρ a.sym.cur m ∧ (∀ v ∈ a.sym.binders, Fit p false v.ty (ρ v.name)) ∧
    ∀ h ∈ a.sym.facts, h.holds p ρ

def Located (points : List Point) (p : Program) (c : Config Window) (s : State) : Prop :=
  ∀ w k x next dst i xs ghosts f g, c.live.stack = .block w::k → machine.fetch w = some (x,next) →
    x.kind = .Call dst (.Fn i) xs ghosts → p.fns[s.live.fid]? = some f → p.fns[i]? = some g →
    Clauses p g s.live.store xs ∧ (duties xs ≠ [] →
      ∃ a ∈ points, a.caller = s.live.fid ∧ a.site = x.site ∧ a.target = i ∧ a.args = xs ∧
        Describes a p f s.live.store)

theorem owes (checked : ∀ a ∈ points, Valid a p)
    (inv : Inv places p M c s) (located : Located points p c s) : Owes Sound p c s := by
  intro w k x next dst i xs ghosts f g top found kind here fn
  obtain ⟨pre,rows⟩ := located w k x next dst i xs ghosts f g top found kind here fn
  refine sound inv top found kind here fn ?_ pre
  by_cases none : duties xs = []
  · simp [Disjoint,none]
  obtain ⟨a,mem,caller,_,_,rfl,ρ,sim,binders,facts⟩ := rows none
  obtain ⟨_,src,made,valid⟩ := checked a mem
  rw [caller,here] at src
  cases src
  exact (atCall inv top found kind here fn sim made).mp (valid ρ binders facts)

structure Tracks (points : List Point) (p : Program) (f : Func) (b : Budget)
    (c : Config Window) (s : State) where
  predicate : Config Window → State → Prop
  initial : predicate c s
  locate : ∀ {z t}, predicate z t → Located points p z t
  preserve : ∀ {z t d}, predicate z t → Go machine engine p f b z t d →
    predicate (step machine p b d.advice z).state d.data

theorem obliged (ok : accepts places p = true) (checked : ∀ a ∈ points, Valid a p)
    (inv : Inv places p M c s) (both : Synced b c s) (tracks : Tracks points p f b c s) :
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

theorem fromBytes {bytes : List UInt8} {code : Block}
    (read : decodeAt k bytes = some p) (ok : accepts places p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (good : Static.Admissible p f args)
    (checked : ∀ a ∈ points, Valid a p)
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
end Makoto.S1.Raw.Full.Calls.Separation.Local
