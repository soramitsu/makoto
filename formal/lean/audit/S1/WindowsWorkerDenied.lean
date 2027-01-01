import HostTypedDeclinedCheck
import WindowsWorkerLaunch

/-! An entry refusal returns an empty handle and runs the checked recovery
    on either cursor. Both Windows failure paths leave the caller alone.
    Only a failed creation after ID assignment moves the next Windows ID. -/
namespace Makoto.S1.Cooperative.Network.Typed.Declined
open Schema Raw.Full
open Makoto.S1.Cooperative.Lifecycle.Windows
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {cfg : Raw.Config Raw.Window}
    {s : Calls.State} {n j : Nat} {r : Receipt Raw.Window}

theorem seedCheck (ok : check Raw.machine p b (solo 0 cfg) s false n j = some r)
    (seed : Seed) : check Raw.machine p b (solo seed cfg) s false n j = some r := by
  exact ok

theorem denied (ok : check Raw.machine p b (solo 0 cfg) s false n j = some r)
    (seed : Seed) (code : Codes Raw.Full.Value) :
    let x := solo (V := Raw.Full.Value) seed cfg
    let y := tick Raw.machine p b code x (Fork.request false)
    y.pool.log = [(1,.handle none)] ∧ y.pool.rest = [] ∧ y.pool.next = 2 ∧
    Links.Trace (Links.start (V := Raw.Full.Value)) [.fail] Links.start ∧
    Links.Trace (Links.start (V := Raw.Full.Value)) [.skip] (Links.rollback Links.start 1) ∧
    (Numbering.decode (V := Raw.Full.Value) [.fail]).key y.pool.next = 2 ∧
    (Numbering.decode (V := Raw.Full.Value) [.skip]).key y.pool.next = 3 ∧
    ∃ xs : List Raw.Advice, xs.length = n ∧
      Exits x (run Raw.machine p b code x (replies false xs r.out)) r.out.value r.out.state.ticks ∧
      Exits (Network.observe Raw.machine x)
        (run Raw.source p b code (Network.observe Raw.machine x) (replies false xs r.out))
        r.out.value r.out.state.ticks := by
  have current := seedCheck ok seed
  obtain ⟨_,path,_⟩ := verified current
  obtain ⟨_,_,_,_,exit⟩ := checked current rfl code
  have op := (Spawn.checked path.read).command
  obtain ⟨pool,_,_⟩ := Fork.forked (a := Fork.request false) (codes := code)
    path.live path.atFork op rfl path.room
  let x := solo (V := Raw.Full.Value) seed cfg
  let q := {x.pool with spent := x.pool.spent + 1}
  obtain ⟨log,rest,next,fail,same,rollback⟩ := Numbering.refused (p := q) (request := false)
    (.nil Links.start) rfl (by simp)
  obtain ⟨skip,_,key⟩ := rollback (by decide)
  dsimp only
  rw [pool]
  have unchanged := congrArg (fun m => m.key (spawn q false).next) same
  exact ⟨log,rest,next,fail,skip,unchanged.trans next,key,exit⟩

#print axioms seedCheck
#print axioms denied
end Makoto.S1.Cooperative.Network.Typed.Declined
