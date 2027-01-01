import WindowsWorkerWait
import CooperativeNetwork

/-! The cooperative lookup and the Windows registry must agree on the
    identity, ownership and published result of the target. A pending
    join installs its reservation before the caller can wait. A worker
    that finished earlier still needs reservation and collection. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {V : Type}

namespace Links
variable {s : State V} {k j : Nat} {value : Option V}

private theorem updateRow {a : Event V} {e : Effect V} {out : Slot V}
    (ok : Valid s) (child : 1 < k) (other : a ≠ .reserve k)
    (go : step (find k s.rows) a = some (out,e)) :
    ∃ t, Step s (.update k a e) t ∧ Valid t ∧ find k t.rows = out := by
  have hit : find k s.rows ≠ none := by intro miss; rw [miss] at go; contradiction
  refine ⟨_,.update child other go,⟨ok.1,ok.2.1,writeOrdered ok.2.2 _ _⟩,?_⟩
  exact (writeRead ok.2.2 hit out k).trans (if_pos rfl)

theorem reserve (ok : Valid s) (child : 1 < k) (other : k ≠ j)
    (row : find k s.rows = some {owner := some j, result := value}) :
    ∃ t, Step s (.update k (.reserve j) .keep) t ∧ Valid t ∧
      find k t.rows = held j value := by
  apply updateRow ok child
  · intro h
    exact other (Event.reserve.inj h).symm
  · simp [row,step,held]

end Links

namespace Join
open Network
variable {pool : Pool V} {worker : Nat} {w : Thread Unit V} {s : Links.State V} {v : V}

/-- The target has no result. The caller blocks on the cooperative ID,
    while the list records the caller under its Windows ID. -/
theorem blocked (ren : Nat → Nat)
    (found : pool.rest.find? (fun t => t.status.id == worker) = some w)
    (live : w.status.result = none) (ok : Links.Valid s)
    (child : 1 < ren worker) (other : ren worker ≠ ren pool.current.id)
    (row : Links.find (ren worker) s.rows = some {owner := some (ren pool.current.id)}) :
    joinOrDetach pool worker true = {pool with current := {pool.current with wait := .join worker}} ∧
    ∃ t, Links.Step s (.update (ren worker) (.reserve (ren pool.current.id)) .keep) t ∧
      Links.Valid t ∧ Links.find (ren worker) t.rows = held (ren pool.current.id) none := by
  exact ⟨by simp [joinOrDetach,found,live],Links.reserve ok child other row⟩

/-- For a completed worker the cooperative call returns immediately.
    The Windows model admits collection of the same value after any
    intervening trace that has not already collected it. -/
theorem finished (ren : Nat → Nat)
    (found : pool.rest.find? (fun t => t.status.id == worker) = some w)
    (done : w.status.result = some v) (ok : Links.Valid s)
    (child : 1 < ren worker) (other : ren worker ≠ ren pool.current.id)
    (row : Links.find (ren worker) s.rows =
      some {owner := some (ren pool.current.id), result := some v}) :
    let k := ren worker
    let j := ren pool.current.id
    joinOrDetach pool worker true = answer (remove pool worker) (.data v) ∧
    ∃ t, Links.Step s (.update k (.reserve j) .keep) t ∧ Links.Valid t ∧
      Links.find k t.rows = held j (some v) ∧
      ∀ xs u, Links.Trace t xs u → (.collect j,.copy j v) ∉ xs.flatMap (actions k) →
        ∃ z, Links.Step u (.update k (.collect j) (.copy j v)) z ∧
          Links.Valid z ∧ Links.find k z.rows = none := by
  obtain ⟨t,reserved,valid,hit⟩ := Links.reserve ok child other row
  refine ⟨by simp [joinOrDetach,found,done],t,reserved,valid,hit,?_⟩
  intro xs u trace pending
  rcases Links.reservation valid hit trace with ⟨_,saved⟩ | ⟨copied,_⟩
  · obtain ⟨z,go,last,gone,_⟩ := Links.collect (Links.projects valid trace).1 child saved
    exact ⟨z,go,last,gone⟩
  · exact False.elim (pending (by rw [copied]; exact List.mem_cons_self))

theorem detachLive (ren : Nat → Nat)
    (found : pool.rest.find? (fun t => t.status.id == worker) = some w)
    (live : w.status.result = none) (ok : Links.Valid s) (child : 1 < ren worker)
    (row : Links.find (ren worker) s.rows = some {owner := some (ren pool.current.id)}) :
    joinOrDetach pool worker false =
      answer (replace pool worker (fun m => {m with detached := true})) .unit ∧
    ∃ t, Links.Step s (.update (ren worker) (.detach (ren pool.current.id)) .keep) t ∧
      Links.Valid t ∧ Links.find (ren worker) t.rows = some {detached := true} := by
  refine ⟨by simp [joinOrDetach,found,live],?_⟩
  exact Links.updateRow ok child (by intro h; cases h) (by simp [row,step])

theorem detachDone (ren : Nat → Nat)
    (found : pool.rest.find? (fun t => t.status.id == worker) = some w)
    (done : w.status.result = some v) (ok : Links.Valid s) (child : 1 < ren worker)
    (row : Links.find (ren worker) s.rows =
      some {owner := some (ren pool.current.id), result := some v}) :
    joinOrDetach pool worker false = answer (remove pool worker) .unit ∧
    ∃ t, Links.Step s (.update (ren worker) (.detach (ren pool.current.id)) (.drop v)) t ∧
      Links.Valid t ∧ Links.find (ren worker) t.rows = none := by
  refine ⟨by simp [joinOrDetach,found,done],?_⟩
  exact Links.updateRow ok child (by intro h; cases h) (by simp [row,step])

end Join
#print axioms Links.reserve
#print axioms Join.blocked
#print axioms Join.finished
#print axioms Join.detachLive
#print axioms Join.detachDone
end Makoto.S1.Cooperative.Lifecycle.Windows
