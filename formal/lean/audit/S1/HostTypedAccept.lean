import HostTypedPlay
namespace Makoto.S1.Cooperative.Network.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {C S U E V : Type} {cur : Raw.Cursor C} {p : Program} {f : Func}
    {b : Raw.Budget} {eng : Raw.Full.Engine S U E} {cfg : Raw.Config C}
    {s : S} {d : Raw.Full.Reply S U} {n : Nat}

variable [DecidableEq U] {log : Playback C S U} {codes : Codes U} {seed : Seed} {idle : U}

/-- The decisive direction for replay. An apparent terminal value
    cannot bypass the type, ownership or resource checks. -/
theorem accepted (law : Raw.Full.Lawful eng) (plain : Local cur eng p f)
    (ok : play cur eng p f b codes idle n (solo seed cfg) s = some log) :
    ∃ out, Raw.Full.drive cur eng p f b n cfg s = .success out := by
  induction n generalizing cfg s log with
  | zero => contradiction
  | succ n ih =>
    have hit : (solo (V := U) seed cfg).stack (solo (V := U) seed cfg).pool.current.id =
        some cfg := rfl
    rw [play] at ok
    simp only [hit,Option.bind_eq_bind,Option.bind_some] at ok
    rw [Raw.Full.drive]
    dsimp only
    cases access : Raw.Full.effectAt cur eng p f s cfg.live.stack with
    | error => simp [access] at ok
    | ok d =>
      simp only [access] at ok
      have cmd := plain cfg s d access
      obtain ⟨alone,quiet⟩ := noSwitch (cfg := cfg) law access
      split at ok <;> try contradiction
      rename_i free
      split at ok <;> try contradiction
      rename_i shape
      simp only [free,shape,↓reduceIte]
      split at ok <;> try contradiction
      · rename_i go empty _
        have one := running (cur := cur) (b := b) codes seed idle cmd alone quiet rfl go
        simp only [empty,Option.getD_none,one,Option.bind_eq_some_iff] at ok
        obtain ⟨r,ran,_⟩ := ok
        obtain ⟨q,done⟩ := ih ran
        simp only [go,empty,done,Raw.Full.Outcome.before]
        exact ⟨_,rfl⟩
      · rename_i v _ returned value _
        split at ok <;> try contradiction
        rename_i finish
        simp only [returned,value,finish,↓reduceIte]
        exact ⟨_,rfl⟩

theorem exactPlayback (law : Raw.Full.Lawful eng) (plain : Local cur eng p f) :
    play cur eng p f b codes idle n (solo seed cfg) s = some log ↔
      ∃ out, Raw.Full.drive cur eng p f b n cfg s = .success out ∧
        log = ⟨final seed out.value out.state.ticks,out.memory,
          supply idle out.value out.choices,out.history⟩ := by
  constructor
  · intro ok
    obtain ⟨out,done⟩ := accepted law plain ok
    have same := (playback law plain done codes seed idle).2.1
    exact ⟨out,done,Option.some.inj (ok.symm.trans same)⟩
  · rintro ⟨out,done,rfl⟩
    exact (playback law plain done codes seed idle).2.1

theorem rejected (law : Raw.Full.Lawful eng) (plain : Local cur eng p f)
    {why : E} {site ticks : Nat}
    (bad : Raw.Full.drive cur eng p f b n cfg s = .rejected why site ticks) :
    play cur eng p f b codes idle n (solo seed cfg) s = none := by
  cases ok : play cur eng p f b codes idle n (solo seed cfg) s with
  | none => rfl
  | some log =>
    obtain ⟨out,done⟩ := accepted law plain ok
    rw [bad] at done
    contradiction

#print axioms accepted
#print axioms exactPlayback
#print axioms rejected
end Makoto.S1.Cooperative.Network.Typed
