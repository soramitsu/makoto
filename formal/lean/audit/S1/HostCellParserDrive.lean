import HostCellParserRun

/-! Replay a successful standalone frame proof up to the first
    unavailable tick of the worker. The reference budget and the
    actual host budget need not be equal. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Parser
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open HostLive.StaticFlow.Sequence (Leaf)
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {x : Context} {s t : Store} {c : Cursor}
    {g : Func} {b : Raw.Budget} {n fuel : Nat} {out : Calls.Good}
    {Q : Store → Raw.Full.Value → Prop}

theorem simulate [Meaning] (who : p.fns[20]? = some g)
    (leaf : Leaf p g Q c s) (sync : Calls.Synced b c (alone x b s))
    (ok : drive Raw.machine Calls.engine p g b n c (alone x b s) = .success out)
    (clean : out.memory.live.store.retired = [])
    (resume : Calls.resume x.worker (some 22) [] out.value = some t)
    (now : (real x c).ticks ≤ 64) (enough : Raw.rank root.budget (real x c) < fuel) :
    ∃ r, run p g fuel (real x c) (active x s) = some r ∧ Valid x t r := by
  induction n generalizing c s out fuel with
  | zero => contradiction
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases room : spent Raw.machine root.budget (real x c) with
      | true =>
        refine ⟨.limit (real x c) (active x s),?_,atLimit now room,room,rfl,s,rfl⟩
        rw [run]
        simp [room]
      | false =>
        cases leaf with
        | move quiet _ stackKept proceed _ =>
          rw [drive] at ok
          dsimp only at ok
          split at ok <;> try contradiction
          rename_i old
          have paid : spent Raw.machine b c = false := Bool.eq_false_iff.mpr old
          split at ok <;> try contradiction
          rename_i d ran
          have actual := effect who quiet ran
          have index : p.fns[(alone x b s).live.fid]? = some g := who
          have splitEffect := Goal.sameStep quiet index ran
          split at ok <;> try contradiction
          rename_i shaped
          split at ok <;> try contradiction
          · rename_i go emptyResult
            cases rest : drive Raw.machine Calls.engine p g b n (Raw.step Raw.machine p b d.advice c).state d.data with
            | rejected => rw [rest] at ok; contradiction
            | success q =>
              rw [rest] at ok
              cases ok
              rcases splitEffect with ⟨e,localStep,rfl,empty⟩|⟨_,_,_,_,_,_,_,_,_,_,_,ret,_⟩
              · have typed := Goal.actTyped (S := (Calls.lifted (alone x b s) e).data) shaped index
                have same := stackKept e localStep empty typed b paid
                have next := proceed e localStep empty typed b paid
                have synced := Calls.synced sync (f := g) ⟨ran,shaped,go,emptyResult⟩
                obtain ⟨running,eq⟩ := advance paid room go same
                have realStep : effectAt Raw.machine (HostLive.Machine.engine emptyObs) p g
                    (active x s) c.live.stack = .ok ⟨active x e.data,e.advice,none⟩ := by
                  rw [actual,translate,emptyResult]
                  rfl
                change (Raw.step Raw.machine p root.budget e.advice (real x c)).status = .running at running
                change (Raw.step Raw.machine p root.budget e.advice (real x c)).state =
                  real x (Raw.step Raw.machine p b e.advice c).state at eq
                have shorter := Raw.decreases Raw.machine p root.budget e.advice (real x c)
                  (by rw [running]; rfl)
                have inTime := within now room running
                rw [eq] at shorter inTime
                rw [Parser.step room realStep running eq]
                exact ih next synced rest clean resume inTime (by omega)
              · cases ret
                contradiction
          · rename_i v ended value
            split at ok <;> try contradiction
            rename_i finished
            cases ok
            rcases splitEffect with ⟨_,_,_,none⟩|⟨_,_,_,_,_,_,_,top,found,kind,_,ret,_⟩
            · rename_i eq
              rw [eq] at value
              change _ = some v at value
              simp [Calls.lifted,none] at value
            · cases ret
              cases value
              have data : effectAt Raw.machine (HostLive.Machine.engine emptyObs) p g
                  (active x s) c.live.stack = .ok ⟨back x t,{},none⟩ := by
                rw [actual,translate]
                simp only [answer who finished clean resume]
                rfl
              exact last now room data (returning top found kind room sync.2.2.1)

#print axioms simulate
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Parser
