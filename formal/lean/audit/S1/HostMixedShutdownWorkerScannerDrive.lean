import HostMixedShutdownWorkerScannerTravel

/-! Lift the successful standalone proof under both callers. A short
    configured clock stops exactly where the host machine is spent. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Scan.Nested
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g frame : Func} {worker b : Raw.Budget}
    {x : Context} {c d e : Cursor} {m u v : Mem} {s t : Store} {a : Raw.Advice}

open HostLive.StaticFlow.Sequence (Leaf)
variable {f : Func} {n : Nat} {out : Calls.Good} {Q : Store → Raw.Full.Value → Prop}

theorem simulate [Meaning] (who : p.fns[20]? = some g)
    (safe : Safe p f g worker x)
    (leaf : Leaf p g Q c s) (sync : Calls.Synced b c (alone x b s))
    (ok : drive Raw.machine Calls.engine p g b n c (alone x b s) = .success out)
    (clean : out.memory.live.store.retired = [])
    (resume : Calls.resume x.worker (some 22) [] out.value = some t)
    (actor : c.live.fid = 20) (start : typed p g s = true) :
    Result p f worker x (real x c) (active x s) t := by
  induction n generalizing c s out with
  | zero => contradiction
  | succ n ih =>
    have here := safe c s actor sync.2.2.1 start
    cases room : spent Raw.machine worker (real x c) with
    | true => exact ⟨_,_,.stop _ _,.inl ⟨room,actor,rfl,s,rfl⟩⟩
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
              obtain ⟨running,eq,fid⟩ := Lift.advance 27 paid room go same
              have realStep : effectAt Raw.machine (HostLive.Machine.engine emptyObs) p g
                  (active x s) c.live.stack = .ok ⟨active x e.data,e.advice,none⟩ := by
                rw [actual,translate,emptyResult]
                rfl
              change (Raw.step Raw.machine p worker e.advice (real x c)).status = .running at running
              change (Raw.step Raw.machine p worker e.advice (real x c)).state =
                real x (Raw.step Raw.machine p b e.advice c).state at eq
              obtain ⟨d,v,path,valid⟩ :=
                ih next synced rest clean resume (fid.trans actor) typed
              exact ⟨d,v,.next here actor room realStep running eq path,valid⟩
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
            have landed := Lift.returning (p := p) 27 top found kind room sync.2.2.1
            refine ⟨⟨x.caller,x.below,c.ticks+27+1⟩,back x t,
              .next here actor room data ?_ ?_ (.stop _ _),.inr ⟨rfl,rfl,rfl⟩⟩
            · exact congrArg Raw.Event.status landed
            exact congrArg Raw.Event.state landed

#print axioms simulate
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Scan.Nested
