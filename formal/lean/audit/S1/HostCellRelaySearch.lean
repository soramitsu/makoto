import HostCellRelayTail

/-! Search for the same atomic service boundary with a changed
    allowance. Each consumed cursor strictly lowers the raw rank.
    The search needs no guess about a sufficient recursion depth. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Budget
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open WorkerTurn (Config Mem)
open Continuous (Plan)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b d : Raw.Budget} {n i j r : Nat}
    {c y : Config} {m u s : Mem} {a : Raw.Advice}

private def scan (c : Config) (i : Nat) (rest : Option Plan) : Option Plan :=
  if c.live.fid == 7 then
    match Raw.Full.place Raw.machine c.live.stack with
    | 47 => some (.lock i)
    | 52 => some (.add i)
    | 53 => some .retire
    | _ => rest
  else rest

private theorem skip (free : spent Raw.machine b c = false)
    (data : effectAt Raw.machine Continuous.eng p f m c.live.stack = .ok ⟨u,a,none⟩)
    (go : (Raw.step Raw.machine p b a c).status = .running) :
    Continuous.find p f b (r+1) i c m =
      scan c i (Continuous.find p f b r (i+1) (Raw.step Raw.machine p b a c).state u) := by
  rw [Continuous.find]
  simp only [free,Bool.not_false,guard,if_true,Option.bind_eq_bind,Option.pure_def,
    Option.bind_some,data,go,scan]
  split <;> try rfl

private theorem pass {rest : Option Plan} (ok : scan c i rest = some (.add (i+(n+1)))) :
    rest = some (.add (i+1+n)) ∧ ∀ x, scan c i x = x := by
  unfold scan at ok ⊢
  split at ok
  · rename_i worker
    simp only [if_pos worker]
    split at ok
    · cases ok
    · have wrong := Plan.add.inj (Option.some.inj ok)
      omega
    · cases ok
    rw [show i+1+n = i+(n+1) by omega]
    exact ⟨ok,fun _ => rfl⟩
  rename_i other
  simp only [if_neg other,show i+1+n = i+(n+1) by omega]
  exact ⟨ok,fun _ => True.intro⟩

theorem rescan (steps : Continuous.run p f d n c m = some (y,s))
    (depth : b.depth = d.depth) (paid : y.ticks < b.steps)
    (worker : y.live.fid = 7) (site : Raw.Full.place Raw.machine y.live.stack = 52)
    (found : Continuous.find p f d j i c m = some (.add (i+n))) (fuel : Raw.rank b c < r) :
    Continuous.find p f b r i c m = some (.add (i+n)) := by
  induction n generalizing c m i j r with
  | zero =>
    rw [Continuous.run] at steps
    split at steps <;> try contradiction
    cases steps
    cases r with
    | zero => omega
    | succ r =>
      have room : spent Raw.machine b y = false := by
        unfold spent; split <;> simp [show ¬ b.steps ≤ y.ticks by omega]
      simp [Continuous.find,room,worker,site,guard]
  | succ n ih =>
    cases j with
    | zero => contradiction
    | succ j =>
      cases r with
      | zero => omega
      | succ r =>
        rw [Continuous.run] at steps
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,
          Bool.not_eq_true'] at steps
        obtain ⟨_,⟨_,room⟩,rest⟩ := steps
        split at rest <;> try contradiction
        rename_i u a data
        split at rest <;> try contradiction
        rename_i go
        have le := Continuous.Rounds.elapsed (Continuous.traced rest).live
        obtain ⟨free,same⟩ := sameStep depth (.inl go) (by omega)
        rw [skip room data go] at found
        obtain ⟨later,equal⟩ := pass found
        have run : (Raw.step Raw.machine p b a c).status = .running := by rw [same,go]
        have lower := Raw.decreases Raw.machine p b a c (by rw [run]; rfl)
        rw [same] at lower
        rw [skip free data run,equal,same,show i+(n+1) = i+1+n by omega]
        exact ih rest later (by omega)

#print axioms rescan
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Budget
