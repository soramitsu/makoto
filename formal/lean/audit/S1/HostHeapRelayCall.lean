import HostHeapRelayCheck

/-! Compose one actual call or return with the continuation saved by
    Raw.step. The heap effect has no authority to choose the resume PC. -/
namespace Makoto.S1.HostReserve.Shared.Relay
open Schema Raw Full Raw.Full.SharedHeap Alias
open Handoff (parked)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {last : Scope} {cell : Cell} {x y z : Window} {k : Spine Window} {tail : Block}
    {fid tick ticks frames site n i j d bound : Nat} {sp : Span} {ids saved slots : List Nat}
    {chain : List Link} {callers : List (Raw.Frame Window)} {u : Child}

theorem returning (pos : machine.rest z = [u.ret])
    (ok : Checked p (current f chain) a slots d i j u)
    (safe : Good (held f chain cell n ids saved (d::slots.erase j)).mem)
    (room : tick+1 ≤ ticks)
    (after : Run bound p f a o (pc fid y k callers (tick+1))
      (held f chain cell n ids saved (d::slots.erase j)) last ticks frames) :
    Run bound p f a o (pc i z [] ((pc fid y k callers tick).live::callers) tick)
      (held f (⟨u.fn,d⟩::chain) cell n ids (pending chain saved slots j) [u.x])
      last ticks (frames+1) := by
  obtain ⟨_,found,_⟩ := StaticBox.Series.head pos
  have good : Good (handles (layout f chain) cell n ids (d::pending chain saved slots j)) := safe
  obtain ⟨done,kept,_⟩ := restored good ok.last
  refine advance (mark := .ret) (t := held f chain cell n ids saved (d::slots.erase j))
    pos found ?_ (by simp) kept
    Alias.view.2.2.2.2 (by exact List.nil_suffix) rfl ?_ room after
  · change useFrame ((restore (layout f chain) u.fn
      (Handoff.inside (layout f chain) u.fn cell n ids (pending chain saved slots j) [u.x]).mem
      d u.x).map fun t => ⟨chain,t⟩) = _
    rw [done]
    rfl
  intro b _ time
  rw [Static.fetched' (k := []) rfl found time rfl]
  rfl

theorem entering (pos : machine.rest x = ⟨pass d i j,site,sp⟩::tail)
    (found : machine.fetch x = some (⟨pass d i j,site,sp⟩,y))
    (pick : route p (pass d i j) = some (d,i,j))
    (ok : Checked p (current f chain) a slots d i j u)
    (safe : Good (held f chain cell n ids saved slots).mem)
    (depth : callers.length+2 ≤ bound) (room : tick+1 ≤ ticks)
    (after : Run bound p f a o
      (pc i (machine.start (u.code ++ [u.ret])) [] ((pc fid y k callers tick).live::callers) (tick+1))
      (held f (⟨u.fn,d⟩::chain) cell n ids (pending chain saved slots j) [0])
      last ticks frames) :
    Run bound p f a o (pc fid x k callers tick)
      (held f chain cell n ids saved slots) last ticks (frames+1) := by
  obtain ⟨ran,kept,_,empty⟩ := pushed ok.slot ok.space ok.on ok.off ok.small safe
  refine advance (mark := .call) pos found ?_ (by simp [pass]) kept Alias.view.2.2.2.2
    (by rw [empty]; exact List.nil_suffix) rfl ?_ room after
  · simp only [perform,pick,ran]
    rfl
  intro b deep time
  rw [Static.fetched' (k := k) rfl found time rfl]
  unfold pass
  rw [Calls.planCall rfl ok.slot ok.body]
  have low : ¬ (pc fid x k callers tick).saved.length + 1 ≥ b.depth := by
    change ¬ callers.length + 1 ≥ b.depth
    omega
  simp only [act,low,if_false]
  rfl

#print axioms entering
#print axioms returning
end Makoto.S1.HostReserve.Shared.Relay
