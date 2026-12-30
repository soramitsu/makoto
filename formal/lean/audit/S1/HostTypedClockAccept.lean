import HostTypedClockRun

/-! A successful scheduler execution must also be a successful typed
    drive. Extra scheduling checks can reject incompatible replies, but
    can never accept a type fault or a short budget. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock
open Schema HostLive
open Raw.Full (number)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C : Type} {obs : Machine.Obs} {cur : Raw.Cursor C}
    {p : Schema.Program} {f : Func} {b : Raw.Budget}
    {m : Machine.Memory obs} {d : Machine.Change obs} {q : Raw.Config C}
    {r : Reading}

variable {S : Type} {eng : Engine S} {view : S → Machine.Memory obs} {s : S}
    {codes : Codes Raw.Full.Value} {seed : Seed} {idle : Raw.Full.Value}
    {log : Playback C S Raw.Full.Value} {t : Meter} {n : Nat}

theorem accepted (compat : Compatible eng view)
    (ok : playWith eng view cur p f b codes idle n (single seed t q) s = some log) :
    ∃ out, Raw.Full.drive cur eng p f b n q s = .success out := by
  induction n generalizing q s t log with
  | zero => contradiction
  | succ n ih =>
    have hit : (single seed t q).stack (single seed t q).pool.current.id = some q := rfl
    have now : (single seed t q).pool.now = t.now := rfl
    rw [playWith] at ok
    simp only [hit,Option.bind_eq_bind,Option.bind_some,now] at ok
    rw [Raw.Full.drive]
    dsimp only
    cases access : Raw.Full.effectAt cur eng p f s q.live.stack with
    | error => simp [access] at ok
    | ok d =>
      simp only [access] at ok
      have fact := compat.valid (q := q) access
      obtain ⟨alone,quiet⟩ := noSwitch (cfg := q) compat.law access
      split at ok <;> try contradiction
      rename_i free
      split at ok <;> try contradiction
      rename_i shape
      simp only [free,shape,↓reduceIte]
      split at ok <;> try contradiction
      rename_i accept
      split at ok <;> try contradiction
      · rename_i go empty _
        have one := running seed idle fact alone quiet (b := b) (by simpa using free) accept go
        simp only [project] at one
        simp only [empty,Option.getD_none,one,Option.bind_eq_some_iff] at ok
        obtain ⟨r,ran,_⟩ := ok
        obtain ⟨u,done⟩ := ih ran
        simp only [go,empty,done,Raw.Full.Outcome.before]
        exact ⟨_,rfl⟩
      · rename_i v _ returned value _
        split at ok <;> try contradiction
        rename_i finish
        simp only [returned,value,finish,↓reduceIte]
        exact ⟨_,rfl⟩

theorem exactPlayback (compat : Compatible eng view) :
    playWith eng view cur p f b codes idle n (single seed t q) s = some log ↔
    ∃ out u, Raw.Full.drive cur eng p f b n q s = .success out ∧
      let rs := readings view cur p b q s out.choices out.history
      forecast codes t rs = some u ∧
      log = ⟨terminal seed u out.value out.state.ticks,out.memory,
        answers idle out.value rs out.choices,out.history⟩ ∧
      run cur p b codes (single seed t q) log.answers = log.state := by
  constructor
  · intro ok
    obtain ⟨out,done⟩ := accepted compat ok
    obtain ⟨_,_,played,replay⟩ := playbackWith compat done codes seed idle t
    rw [ok] at played
    obtain ⟨u,good,eq⟩ := Option.map_eq_some_iff.mp played.symm
    exact ⟨out,u,done,good,eq.symm,by rw [← eq]; exact replay u good⟩
  · rintro ⟨out,u,done,good,rfl,_⟩
    have same := (playbackWith compat done codes seed idle t).2.2.1
    rw [same,good]
    rfl

theorem rejected (compat : Compatible eng view) {why : Raw.Full.Fault} {site ticks : Nat}
    (bad : Raw.Full.drive cur eng p f b n q s = .rejected why site ticks) :
    playWith eng view cur p f b codes idle n (single seed t q) s = none := by
  cases ok : playWith eng view cur p f b codes idle n (single seed t q) s with
  | none => rfl
  | some log =>
    obtain ⟨out,done⟩ := accepted compat ok
    rw [bad] at done
    contradiction

#print axioms accepted
#print axioms exactPlayback
#print axioms rejected
end Makoto.S1.Cooperative.Network.Typed.Clock
