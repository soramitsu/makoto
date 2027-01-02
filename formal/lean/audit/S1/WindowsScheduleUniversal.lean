import WindowsScheduleCoverage
import WindowsScheduleCovered

/-! Use one verified set of leaves for all initial scheduler seeds.
    The task order is recovered from actual executions. The source
    cursor follows the same calls, switches and returns, and both
    have a checked current frame and checked peers at every live cut. -/
namespace Makoto.S1.Cooperative.Network.Explore
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {C V : Type}

variable [DecidableEq V] {bs : List UInt8} {depth fuel i : Nat} {b : Raw.Budget} {c : Codes V}
    {data : Tapes V} {leaves : List (Leaf Raw.Window V)} {p : Program}

def CheckedRun (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget) (c : Codes V)
    (i : Nat) (seed : Seed) (ids : List Nat) (xs : List (Answer V)) (t : System C V) :=
  let s := initial cur p i seed (V := V)
  Route cur p b c s ids xs t ∧ run cur p b c s xs = t ∧
    (∀ tail, run cur p b c s (xs ++ tail) = t) ∧
    ∀ front a rest, xs = front ++ a::rest →
      let atCut := run cur p b c s front
      Registry.Ready cur p atCut ∧ atCut.pool.stop = .live ∧
      ids[front.length]? = some atCut.pool.current.id

theorem checkedRun {cur : Raw.Cursor C} {seed : Seed} {ids : List Nat}
    {xs : List (Answer V)} {t : System C V}
    (scan : Registry.check bs depth i = some p)
    (path : Route cur p b c (initial cur p i seed) ids xs t) :
    CheckedRun cur p b c i seed ids xs t := by
  refine ⟨path,path.finished.1,path.finished.2.2,?_⟩
  intro front a rest cut
  have live := path.before cut
  exact ⟨Registry.ready scan seed front live.1,live⟩

def Covers (p : Program) (i : Nat) (b : Raw.Budget) (c : Codes V)
    (fuel : Nat) (data : Tapes V) (leaves : List (Leaf Raw.Window V)) :=
  ∀ seed, ∃ z ∈ leaves, ∃ t xs v,
    z.order.length = xs.length ∧ xs.length ≤ fuel ∧
    Reads data z.order xs z.rest ∧ (∀ k, stream z.order xs k ++ z.rest k = data k) ∧
    hide t = z.state ∧ t.pool.stop = .returned v ∧
    CheckedRun Raw.machine p b c i seed z.order xs t ∧
    CheckedRun Raw.source p b c i seed z.order xs (observe Raw.machine t)

theorem covers (scan : Registry.check bs depth i = some p)
    (ok : explore Raw.machine p b c fuel data (initial Raw.machine p i 0) = some leaves) :
    Covers p i b c fuel data leaves := by
  intro seed
  obtain ⟨z,mem,t,xs,path,last,read,bound⟩ :=
    coverage (s := initial Raw.machine p i seed) (cur := Raw.machine) (p := p) (b := b)
      (c := c) (fuel := fuel) (data := data) ok
  have src := path.source
  rw [start] at src
  obtain ⟨v,done⟩ := path.finished.2.1
  exact ⟨z,mem,t,xs,v,read.reconstruct.1,bound,read,read.reconstruct.2,last,done,
    checkedRun scan path,checkedRun scan src⟩

theorem universal (ok : verify bs depth b c fuel data = some leaves) :
    ∃ p i, (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some i ∧
      Registry.check bs depth i = some p ∧ Covers p i b c fuel data leaves := by
  obtain ⟨p,i,scan,root,tree⟩ := accepted ok
  exact ⟨p,i,(Registry.accepted scan).1,root,scan,covers scan tree⟩

#print axioms checkedRun
#print axioms covers
#print axioms universal
end Makoto.S1.Cooperative.Network.Explore
