import HostMixedShutdownWritebackEvent

/-! Simulate the certified standalone shift on the worker's clock.
    The checked local instruction stream contains no calls. Every
    running transition keeps the private activation and consumes
    exactly the same source instruction on both clocks. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Slide
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Worker (IOState)
open Raw.EchoBudget.Guards (Watch Bound Caller sampled)
open Raw (erase machine)
variable {p : Schema.Program} {g f shift : Func} {worker b : Raw.Budget}
    {x : Context} {c d e : Config} {m u v : Mem} {s t : Store} {a : Raw.Advice}
    {first view next : Watch} {initial : Config} {before : Mem} {answer : Calls.State}
variable {fuel : Nat} {out : Calls.Good}

theorem independent {k : Raw.Spine Raw.Window} :
    effectAt machine eng p g m k = effectAt machine eng p f m k := by
  match k with
  | [] | .loop .. :: _ => rfl
  | .block w :: _ =>
    simp only [effectAt]
    split <;> rfl

theorem simulate [Meaning] (who : p.fns[6]? = some f)
    (safe : Safe p g f worker x)
    (observe : Samples p g worker initial before first)
    (quiet : Quiet p g worker initial before first)
    (sync : Calls.Synced b c (alone x b s))
    (ok : drive machine Calls.engine p f b fuel c (alone x b s) = .success out)
    (resume : Calls.answer p (stack x out.memory.live.store) out.memory.live.store out.value =
      .ok {data := answer})
    (actor : c.live.fid = 6) (start : typed p f s = true)
    (past : Logged p g worker initial before first (real x c) (active x s) view)
    (paid : Credit p worker (real x c) view) :
    Finished p g worker initial before first x answer (real x c) (active x s) := by
  induction fuel generalizing c s out view with
  | zero => contradiction
  | succ n ih =>
    have here := safe c s actor sync.2.2.1 start
    have room : spent machine worker (real x c) = false := by
      obtain ⟨_,_,credit⟩ := paid
      exact Raw.EchoBudget.notSpent credit
    have plain : Raw.Full.Goal.Quiet c.live.stack := quiet (c := real x c) past actor
    rw [drive] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i old
    have can : spent machine b c = false := Bool.eq_false_iff.mpr old
    split at ok <;> try contradiction
    rename_i d ran
    have actual := effect who plain ran
    have index : p.fns[(alone x b s).live.fid]? = some f := who
    have splitEffect := Goal.sameStep plain index ran
    split at ok <;> try contradiction
    rename_i shaped
    split at ok <;> try contradiction
    · rename_i go emptyResult
      cases rest : drive machine Calls.engine p f b n (Raw.step machine p b d.advice c).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success q =>
        rw [rest] at ok
        cases ok
        rcases splitEffect with ⟨e,_,rfl,empty⟩|⟨_,_,_,_,_,_,_,_,_,_,_,ret,_⟩
        · have typed := Goal.actTyped (S := (Calls.lifted (alone x b s) e).data) shaped index
          have synced := Calls.synced sync (f := f) ⟨ran,shaped,go,emptyResult⟩
          have same : (Raw.step machine p b e.advice c).state.saved = c.saved :=
            (List.length_eq_zero_iff.mp synced.1).trans (List.length_eq_zero_iff.mp sync.1).symm
          obtain ⟨running,eq,fid⟩ := Scan.Nested.Lift.advance x.offset can room go same
          have realStep : effectAt machine eng p g (active x s) c.live.stack =
              .ok ⟨active x e.data,e.advice,none⟩ := by
            rw [independent (f := f),actual,translate,emptyResult]
            rfl
          obtain ⟨next,history,credit,edge⟩ := event observe past paid here actor realStep running eq
          obtain ⟨tick,last,after,bound,complete,left,path⟩ :=
            ih synced rest resume (fid.trans actor) typed history credit
          exact ⟨tick,last,after,bound,complete,left,edge.chain path⟩
        · cases ret
          contradiction
    · rename_i v ended value
      split at ok <;> try contradiction
      cases ok
      rcases splitEffect with ⟨_,_,_,none⟩|⟨_,_,_,_,_,_,_,top,found,kind,_,ret,_⟩
      · rename_i eq
        rw [eq] at value
        change _ = some v at value
        simp [Calls.lifted,none] at value
      · cases ret
        cases value
        have data : effectAt machine eng p g (active x s) c.live.stack =
            .ok ⟨back x answer,{},none⟩ := by
          rw [independent (f := f),actual,translate]
          exact congrArg (HostLive.Machine.ordinary (active x s)) resume
        have landed := Scan.Nested.Lift.returning (p := p) x.offset top found kind room sync.2.2.1
        obtain ⟨last,history,credit,edge⟩ := event observe past paid here actor data
          (congrArg Raw.Event.status landed) (congrArg Raw.Event.state landed)
        exact ⟨c.ticks+x.offset+1,last,by omega,clockBound credit,history,credit,edge⟩

#print axioms independent
#print axioms simulate
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Slide
