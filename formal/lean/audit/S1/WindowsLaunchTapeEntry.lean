import WindowsLaunchTapeDrive
import WindowsLaunchTapePath
import WindowsLaunchObserved
import HostTypedReserve
import HostTypedHost

/-! Any successful reservation execution in a program with local host
    operations generates its full tree. This includes successful returns
    from retrying calls and tests outside the executable entry. -/
namespace Makoto.S1.Cooperative.Network.Typed.LaunchTape
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : HostBox.Obs} {p : Schema.Program} {req : HostBox.Request obs}
    {out : Result obs}

def Exact (p : Schema.Program) (req : HostBox.Request obs) (out : Result obs) :=
  let xs := answers out
  ∀ c : Codes Raw.Full.Value,
    Draws.tree Raw.machine p req.budget c xs.length (script xs)
      (initial Raw.machine p req.fid 0) = some [leaf 0 out.value out.state.ticks xs.length] ∧
    (∀ k, k < xs.length → Draws.tree Raw.machine p req.budget c k (script xs)
      (initial Raw.machine p req.fid 0) = none) ∧
    ∀ seed, ReserveScheduled p req c seed out ∧
      ∀ (alloc : Nat → Bool) n,
        Draws.play Raw.machine p req.budget c xs.length (script xs)
          (initial Raw.machine p req.fid seed) alloc n =
            some (leaf seed out.value out.state.ticks xs.length) ∧
        Draws.play Raw.source p req.budget c xs.length (script xs)
          (initial Raw.source p req.fid seed) alloc n =
            some (leaf seed out.value out.state.ticks xs.length) ∧
        Explore.Route Raw.machine p req.budget c (initial Raw.machine p req.fid seed)
          (List.replicate xs.length 1) xs (final seed out.value out.state.ticks) ∧
        Explore.Route Raw.source p req.budget c (initial Raw.source p req.fid seed)
          (List.replicate xs.length 1) xs (final seed out.value out.state.ticks)

theorem fromEntry (clear : noTimers p = true) (ok : HostReserve.enter p req = .success out) :
    Exact p req out := by
  intro c
  let xs := answers out
  obtain ⟨g,q,m,_,hit,_,done⟩ := reserveOpened ok
  have tree := fromDrive (HostReserve.lawful obs req.oracle)
    (reserve Raw.machine obs req.oracle g (scanned clear)) done c Raw.Full.unit
  rw [← start 0 hit] at tree
  have played (seed : Seed) (alloc : Nat → Bool) (n : Nat) :=
    let played := reserveBoth (scanned clear) ok c seed
    have ran : run Raw.machine p req.budget c (initial Raw.machine p req.fid seed) xs =
        final seed out.value out.state.ticks := by
      obtain ⟨_,_,_,_,_,_,_,_,ran,_⟩ := played
      exact ran
    concrete tree ran alloc n
  refine ⟨tree,?_,fun seed => ⟨reserveBoth (scanned clear) ok c seed,?_⟩⟩
  · intro k short
    have hit := (played 0 (fun _ => false) 0).1
    exact tooShort hit (by simp [leaf]) short
  intro alloc n
  obtain ⟨ran,path⟩ := played seed alloc n
  have source := Draws.sourcePlay ran
  have model := path.source
  rw [Network.start] at source model
  exact ⟨ran,source,path,model⟩

#print axioms fromEntry
end Makoto.S1.Cooperative.Network.Typed.LaunchTape
