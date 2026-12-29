import DataCallStoreBinders

/-! At each reached call recover the symbolic state, binder types and
    vector observations from the ordinary machine invariant. A path
    proof supplies the site and the facts of the selected branch. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable [Meaning] {p : Program} {f g : Func} {s : State} {c : Config Window}
  {M : Nat → Nat} {a : Site} {sites : List Site} {b : Budget}

structure Checked (a : Site) (p : Program) : Prop where
  valid : Valid a p
  canonical : ∀ f, p.fns[a.caller]? = some f →
    a.sym = symbols p f a.sym.facts ∧ a.vector = vector f

theorem describes {r : Rule} (inv : Inv r p M c s) (here : p.fns[s.live.fid]? = some f)
    (ok : Checked a p) (caller : a.caller = s.live.fid)
    (path : ∀ h ∈ a.sym.facts, h.holds p (valuation f s.live.store a.args)) :
    Describes a p f g s.live.store := by
  obtain ⟨_,⟨h,st,stands,_,model,_⟩,_⟩ := inv.both
  cases Option.some.inj (stands.fn.symm.trans here)
  obtain ⟨sym,measures⟩ := ok.canonical _ (caller ▸ here)
  refine ⟨_,?_,?_,path,fun op _ _ => ?_⟩
  · rw [sym]
    exact sim model
  · rw [sym]
    exact binders model
  · rw [measures]
    exact measured _ _ _ _

def Facts (sites : List Site) (p : Program) (c : Config Window) (s : State) : Prop :=
  ∀ w k x next dst i xs ghosts f g, c.live.stack = .block w::k → machine.fetch w = some (x,next) →
    x.kind = .Call dst (.Fn i) xs ghosts → p.fns[s.live.fid]? = some f → p.fns[i]? = some g →
    (duties xs ≠ [] ∨ ∃ op, opOf g = some op ∧ demands op = true) →
      ∃ a ∈ sites, a.caller = s.live.fid ∧ a.site = x.site ∧ a.target = i ∧ a.args = xs ∧
        ∀ h ∈ a.sym.facts, h.holds p (valuation f s.live.store xs)

theorem owes (checked : ∀ a ∈ sites, Checked a p)
    (inv : Inv places p M c s) (facts : Facts sites p c s) : Owes Sound p c s := by
  refine Pre.owes (fun a mem => (checked a mem).valid) inv ?_
  intro w k x next dst i xs ghosts f g top found kind here fn need
  obtain ⟨a,mem,caller,site,target,rfl,path⟩ :=
    facts w k x next dst i xs ghosts f g top found kind here fn need
  exact ⟨a,mem,caller,site,target,rfl,describes inv here (checked a mem) caller path⟩

theorem along {r : Rule} {needs : Needs} (law : Lends r needs)
    (ok : accepts r p = true)
    (dueAt : ∀ {z t}, Inv r p M z t → Facts sites p z t → Owes needs p z t)
    (inv : Inv r p M c s) (both : Synced b c s)
    (facts : ∀ n z t, Live machine engine p f b n c s z t → Inv r p M z t → Facts sites p z t) :
    Obliged needs p f b c s := by
  intro k z t path
  induction path with
  | here => exact dueAt inv (facts _ _ _ (.here _ _) inv)
  | @more n c z s t d go later ih =>
    have due := dueAt inv (facts _ _ _ (.here _ _) inv)
    have next := advance law (checkedAll ok) inv both due (unspent (.inl go.2.2.1)) (h := f)
    rw [go.1] at next
    rcases next.2 with ⟨_,_,inv⟩ | ⟨done,_⟩
    · exact ih inv (synced both go) (fun _ _ _ rest => facts _ _ _ (.more go rest))
    · rw [go.2.2.1] at done; contradiction

theorem obligedAt (ok : accepts places p = true) (checked : ∀ a ∈ sites, Checked a p)
    (inv : Inv places p M c s) (both : Synced b c s)
    (facts : ∀ n z t, Live machine engine p f b n c s z t → Inv places p M z t → Facts sites p z t) :
    Obliged Sound p f b c s :=
  along placesLend ok (fun inv facts => owes checked inv facts) inv both facts

theorem obliged (ok : accepts places p = true) (checked : ∀ a ∈ sites, Checked a p)
    (inv : Inv places p M c s) (both : Synced b c s)
    (facts : ∀ n z t, Live machine engine p f b n c s z t → Facts sites p z t) :
    Obliged Sound p f b c s :=
  obligedAt ok checked inv both (fun n z t path _ => facts n z t path)

theorem fromBytes {bytes : List UInt8} {code : Block} {fid k n : Nat} {args : List Value}
    (read : decodeAt k bytes = some p) (ok : accepts places p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (good : Static.Admissible p f args)
    (checked : ∀ a ∈ sites, Checked a p)
    (facts : ∀ c m, Begins p fid args b f c m → ∀ k z t,
      Live machine engine p f b k c (boot f fid m b) z t → Facts sites p z t) :
    (∀ q, Represents bytes q ↔ q = p) ∧
    ((∃ out, entryAt k bytes fid args b n = .success out ∧ Ensures p fid args b n out ∧ Lengths p f args out) ∨
    ∃ why i ticks, entryAt k bytes fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  refine ⟨uniqueAt read,placesFromBytesAt read ok index body good ?_⟩
  intro c m begins
  exact obliged ok checked (entered (ofAccepts ok begins.2.1 begins.2.2.1) begins)
    (bootSynced begins.1 begins.2.2.1) (facts c m begins)

#print axioms describes
#print axioms owes
#print axioms along
#print axioms obligedAt
#print axioms obliged
#print axioms fromBytes
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
